/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DetectionPower
public import MathlibExt.Probability.Distributions.BinomialMoments

@[expose] public section

namespace WantedExt.Biology.TumorMutationalBurdenWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- **Binomial sampling error of panel-based tumor mutational burden.** TMB counts somatic
coding base substitutions and short indels per megabase. Under independent mutation events
with per-base probability `p = τ / 10^6`, a panel of `m > 0` megabases examines exactly the
integer number `n = 10^6 * m` of bases. Its mutation count has law `Bin(ℝ, n, p)` and its
TMB estimator is `M / m`. For true TMB `τ > 0`, the estimator is unbiased, has variance
`τ * (1 - τ / 10^6) / m`, and has coefficient of variation
`sqrt (1 - τ / 10^6) / sqrt (τ * m)`.

The unit-interval parameter and `hp` enforce the necessary condition `τ ≤ 10^6`.
The small-probability approximations `Var ≈ τ / m` and `CV ≈ 1 / sqrt (τ * m)` are stated
as relative-error bounds: for every tolerance `ε ≥ 0`, if `p ≤ ε`, each relative error
is at most `ε`. The exact CV formula gives inverse-square-root dependence on panel size
for fixed TMB; the approximate formula has that dependence on the expected count `τ * m`.
The source's observations near half a megabase concern simulated panels.

Source: Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape
of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data"
and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2. -/
theorem_wanted binomial_sampling_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → ℝ)
    (n : ℕ) (τ m : ℝ) (p : I) (hτ : 0 < τ) (hm : 0 < m)
    (hn : (n : ℝ) = 10 ^ 6 * m) (hp : (p : ℝ) = τ / 10 ^ 6)
    (hM : HasLaw M Bin(ℝ, n, p) P) :
    let tmb := fun ω => M ω / m
    let v := Var[tmb; P]
    let cv := Real.sqrt v / τ
    (∀ k : ℕ, P.real {ω | M ω = (k : ℝ)} =
      MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf n (τ / 10 ^ 6) k) ∧
    (∫ ω, tmb ω ∂P) = τ ∧
    v = τ * (1 - τ / 10 ^ 6) / m ∧
    cv = Real.sqrt ((1 - τ / 10 ^ 6) / (τ * m)) ∧
    cv = Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) ∧
    (∀ ε : ℝ, 0 ≤ ε → τ / 10 ^ 6 ≤ ε →
      |v / (τ / m) - 1| ≤ ε ∧
      |cv / (1 / Real.sqrt (τ * m)) - 1| ≤ ε)

end WantedExt.Biology.TumorMutationalBurdenWanted
