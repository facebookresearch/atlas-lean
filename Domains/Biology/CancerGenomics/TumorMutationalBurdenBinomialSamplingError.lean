/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# Binomial sampling error of panel-based tumor mutational burden

`binomial_sampling_error` gives the count
probabilities, expectation, variance, coefficient of variation and relative approximation
errors for a binomial mutation count with positive true burden and panel size.

## Main results

* `binomial_sampling_error` proves the exact
  formulas and bounds when the per-base probability belongs to the unit interval and the
  panel examines an integer number of bases.

## References

* Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape
  of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data"
  and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- **Binomial sampling error of panel-based tumor mutational burden.** TMB counts somatic
coding base substitutions and short indels per megabase. Under independent mutation events
with per-base probability `p = τ / 10^6`, a panel of `m > 0` megabases examines exactly the
integer number `n = 10^6 * m` of bases. Its mutation count has law `Bin(ℝ, n, p)` and its
TMB estimator is `M / m`. For true TMB `τ > 0`, the estimator is unbiased, has variance
`τ * (1 - τ / 10^6) / m`, and has coefficient of variation
`sqrt (1 - τ / 10^6) / sqrt (τ * m)`.

The success probability `p` lies in `[0, 1]`, which forces `τ ≤ 10^6`.
The small-probability approximations `Var ≈ τ / m` and `CV ≈ 1 / sqrt (τ * m)` are stated
as relative-error bounds: for every tolerance `ε ≥ 0`, if `p ≤ ε`, each relative error
is at most `ε`. The exact CV formula gives inverse-square-root dependence on panel size
for fixed TMB; the approximate formula has that dependence on the expected count `τ * m`.
The source's observations near half a megabase concern simulated panels.

Source: Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape
of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data"
and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2. -/
public theorem binomial_sampling_error {Ω : Type*} [MeasurableSpace Ω]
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
    := by
  dsimp only
  have hm0 : m ≠ 0 := hm.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hp0 : 0 ≤ τ / 10 ^ 6 := hp ▸ p.property.1
  have hp1 : τ / 10 ^ 6 ≤ 1 := hp ▸ p.property.2
  have hq : 0 ≤ 1 - τ / 10 ^ 6 := sub_nonneg.mpr hp1
  have hmean : (∫ ω, M ω / m ∂P) = τ := by
    rw [integral_div, integral_of_hasLaw_binomial hM, hp, hn]
    field_simp
  have hv : Var[fun ω => M ω / m; P] = τ * (1 - τ / 10 ^ 6) / m := by
    simp only [div_eq_mul_inv, variance_mul_const, variance_of_hasLaw_binomial hM]
    rw [hn, hp]
    field_simp
  have hcv : Real.sqrt (Var[fun ω => M ω / m; P]) / τ =
      Real.sqrt ((1 - τ / 10 ^ 6) / (τ * m)) := by
    calc
      _ = Real.sqrt (Var[fun ω => M ω / m; P] / τ ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg τ), Real.sqrt_sq hτ.le]
      _ = _ := by
        congr 1
        rw [hv]
        field_simp
  have hcv' : Real.sqrt (Var[fun ω => M ω / m; P]) / τ =
      Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) :=
    hcv.trans (Real.sqrt_div hq _)
  refine ⟨?_, hmean, hv, hcv, hcv', ?_⟩
  · intro k
    rw [hM.measureReal_eq (p := fun x : ℝ => x = (k : ℝ)) (measurableSet_singleton _)]
    change Bin(ℝ, n, p).real {(k : ℝ)} = _
    rw [map_cast_binomial_real_singleton, hp]
    rfl
  · intro ε _ hε
    constructor
    · rw [hv]
      have he : τ * (1 - τ / 10 ^ 6) / m / (τ / m) - 1 = -(τ / 10 ^ 6) := by
        field_simp
        ring
      rw [he, abs_neg, abs_of_nonneg hp0]
      exact hε
    · rw [hcv']
      have hs : Real.sqrt (τ * m) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hτ hm)).ne'
      have he : Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) /
          (1 / Real.sqrt (τ * m)) = Real.sqrt (1 - τ / 10 ^ 6) := by
        field_simp
      rw [he, abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_one.2 (by linarith)))]
      have hroot : 1 - τ / 10 ^ 6 ≤ Real.sqrt (1 - τ / 10 ^ 6) :=
        Real.le_sqrt_self_iff.2 (by linarith)
      linarith

end Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError
