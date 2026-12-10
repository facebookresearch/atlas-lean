/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.SubGaussianBoundary
public import MathlibExt.Probability.AzumaInequality

/-!
# Tests for time-uniform boundaries with conditionally sub-Gaussian increments

Bounded martingale differences satisfy the hypotheses (through the conditional Hoeffding lemma
`ProbabilityTheory.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`), so the one-sided and
two-sided boundaries apply to them. The `1`-sub-Gaussian form over times `n ≥ 1` follows from the
general statement, the zero process gives a non-vacuity check of the supermartingale, and every
axiom report is pinned.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.SubGaussianBoundary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- Bounded martingale differences: increments in `[a, b]` with conditional mean `0` satisfy the
hypotheses with variance proxy `((b - a) / 2) ^ 2`, so the one-sided boundary holds. -/
example (hX : StronglyAdapted ℱ X) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, X (i + 1) ω ∈ Set.Icc a b)
    (hc : ∀ i, μ[X (i + 1) | ℱ i] =ᵐ[μ] 0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * n / 2 + log (1 / α) / t
      ≤ ∑ i ∈ Finset.range n, X (i + 1) ω} ≤ α :=
  measureReal_exists_le_sum_of_hasCondSubgaussianMGF hX
    (fun i ↦ hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i)
      ((hX (i + 1)).mono (ℱ.le (i + 1))).measurable.aemeasurable (hb i) (hc i)) ht hα

/-- The same bounded increments give the two-sided boundary with `log (2 / α)`. -/
example (hX : StronglyAdapted ℱ X) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, X (i + 1) ω ∈ Set.Icc a b)
    (hc : ∀ i, μ[X (i + 1) | ℱ i] =ᵐ[μ] 0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * n / 2 + log (2 / α) / t
      ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|} ≤ α :=
  measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF hX
    (fun i ↦ hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i)
      ((hX (i + 1)).mono (ℱ.le (i + 1))).measurable.aemeasurable (hb i) (hc i)) ht hα

/-- The `1`-sub-Gaussian form over times `n ≥ 1`:
`P(∃ n ≥ 1, S n ≥ t n / 2 + log (1 / α) / t) ≤ α`. -/
example (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      t * n / 2 + log (1 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω} ≤ α := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_le_sum_of_hasCondSubgaussianMGF hX hsubG ht hα)
  rintro ω ⟨n, -, hn⟩
  exact ⟨n, by simpa using hn⟩

/-- Non-vacuity of the supermartingale: the zero process is conditionally sub-Gaussian with
variance proxy `0`, and its exponential process is the constant `1`. -/
example (t : ℝ) :
    Supermartingale (fun n (_ : Ω) ↦ exp (t * ∑ _i ∈ Finset.range n, (0 : ℝ)
      - ((0 : ℝ≥0) : ℝ) * t ^ 2 * n / 2)) ℱ μ :=
  supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF (X := fun _ _ ↦ (0 : ℝ)) (c := 0)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ HasCondSubgaussianMGF.fun_zero) t

/-- info: 'ProbabilityTheory.hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.measureReal_exists_le_sum_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_le_sum_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF

end MathlibExtTest.SubGaussianBoundary
