/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Moments.SubGaussianMaximal

/-!
# Tests for the maximal inequalities for sums of independent sub-Gaussian variables
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathlibExtTest.Probability.Moments.SubGaussianMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/- A random variable in `[0, 1]`, centred at its mean, has mean `0`, as Hoeffding's lemma makes it
sub-Gaussian. -/
example {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    μ[fun ω ↦ X ω - μ[X]] = 0 :=
  (hasSubgaussianMGF_of_mem_Icc hX.aemeasurable hb).integral_eq_zero

/- The maximal Hoeffding inequality for independent variables in `[0, 1]` centred at their means,
which are sub-Gaussian with parameter `1/4`: the probability that a partial sum of at most `n`
terms reaches `ε > 0` is at most `exp (-2 ε² / n)`. -/
example {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤ exp (-2 * ε ^ 2 / n) := by
  refine (HasSubgaussianMGF.measure_exists_sum_range_ge_le_of_iIndepFun hmeas h_indep h_subG n
    hε).trans_eq ?_
  congr 1
  norm_num
  ring

/- The peeling bound for the same variables: the probability that `√(n L) < ∑_{i < n} X i` for
some `1 ≤ n ≤ 7` is at most `3 exp (-L)`, as `⌊log₂ 7⌋ = 2`. -/
example {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | ∃ n ∈ Finset.Icc (1 : ℕ) 7, √((n : ℝ) * L) < ∑ i ∈ Finset.range n, X i ω} ≤
      3 * exp (-L) := by
  have h := HasSubgaussianMGF.measure_exists_sqrt_lt_sum_range_le_of_iIndepFun hmeas h_indep
    (by norm_num) h_subG 7 hL
  have hlog : Nat.log 2 7 = 2 := by decide
  rw [hlog] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.Probability.Moments.SubGaussianMaximal
