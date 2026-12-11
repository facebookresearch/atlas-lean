/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Combining sequenced and imputed association statistics

A variant is tested in `n` sequenced individuals and, separately, in `m` individuals
whose genotypes are imputed with squared correlation `r2 ∈ (0, 1]` between imputed
dosage and true genotype. The two association statistics are independent with
`Zseq ~ N(η * sqrt n, 1)` and `Zimp ~ N(η * sqrt (r2 * m), 1)`, where `η` is an
effect-size parameter (`η = 0` under the null). With `c = n / (n + r2 * m)`, the
sample-size weighted meta-analysis statistic
`Z = sqrt c * Zseq + sqrt (1 - c) * Zimp` satisfies
`Z ~ N(η * sqrt (n + r2 * m), 1)`. For `η > 0` this weighting maximizes
the mean among all `a * Zseq + b * Zimp` with `a^2 + b^2 = 1`; for every `η` it
maximizes the absolute value of the mean. The two-sided level-`α` power with
critical value `z = z_{1-α/2}` is `1 - ∫_{-z}^{z} φ(u - μ) du` with
`μ = η * sqrt (n + r2 * m)` and `φ` the standard normal density.

The quantile `z_{1-α/2}` is the `1 - α/2` quantile of the standard normal law, stated
via its cumulative distribution function.

Sources: C. Quick, P. Anugu, S. Musani et al., "Sequencing and imputation in GWAS:
cost-effective strategies to increase power and genomic coverage across diverse
populations", Genetic Epidemiology 44 (2020), https://doi.org/10.1002/gepi.22326
(PMC7449570). Section 2.3, the combined statistic `Z_nm` and the power formula.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SequencedImputedMetaAnalysisWanted

open MeasureTheory Set ProbabilityTheory

/-- **Combined sequenced and imputed statistic** (Quick et al. 2020, Section 2.3).
With `Zseq ~ N(η√n, 1)` independent of `Zimp ~ N(η√(r2·m), 1)`, `r2 ∈ (0, 1]`, and
`c = n / (n + r2·m)` (`c = 0` when `n = m = 0`), the statistic `Z = √c·Zseq + √(1-c)·Zimp` has law
`N(η√(n+r2·m), 1)`; for `η > 0` it maximizes the mean over `a·Zseq + b·Zimp` with
`a²+b² = 1`, for every `η` it maximizes the absolute mean, and for `α ∈ (0, 1)`
with `z_{1-α/2}` the standard-normal `1-α/2` quantile, the rejection probability
`P(|Z| > z)` equals `1 - ∫_{-z}^{z} φ(u-μ) du`, with `μ = η√(n+r2·m)` and `φ` the standard
normal density.

Source: Quick et al. (2020), Section 2.3, for the combined statistic, its law and the power
formula, which is printed there without the leading `1 -`; the two weight-optimality
conjuncts are not stated there. -/
public theorem_wanted sequenced_imputed_meta_analysis
    {n m : ℕ}
    {r2 : ℝ} (hr2pos : 0 < r2) (hr2le : r2 ≤ 1)
    {η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Zseq Zimp : Ω → ℝ)
    (hseq : HasLaw Zseq (gaussianReal (η * Real.sqrt (n : ℝ)) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * Real.sqrt (r2 * (m : ℝ))) 1) P)
    (hindep : IndepFun Zseq Zimp P) :
    let c : ℝ := (n : ℝ) / ((n : ℝ) + r2 * (m : ℝ))
    let Z : Ω → ℝ := fun ω => Real.sqrt c * Zseq ω + Real.sqrt (1 - c) * Zimp ω
    let μ : ℝ := η * Real.sqrt ((n : ℝ) + r2 * (m : ℝ))
    HasLaw Z (gaussianReal μ 1) P ∧
    (0 < η → ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      a * (η * Real.sqrt (n : ℝ)) + b * (η * Real.sqrt (r2 * (m : ℝ))) ≤ μ) ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      |a * (η * Real.sqrt (n : ℝ)) + b * (η * Real.sqrt (r2 * (m : ℝ)))| ≤ |μ|) ∧
    (∀ α z : ℝ, 0 < α → α < 1 → cdf (gaussianReal 0 1) z = 1 - α / 2 →
      P.real {ω | z < |Z ω|} = 1 - ∫ u in Icc (-z) z, gaussianPDFReal 0 1 (u - μ))

end WantedExt.Biology.StatisticalGenetics.SequencedImputedMetaAnalysisWanted
