/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinPoissonProcess

namespace MathlibExtTest.Probability.ChenSteinPoissonProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open ProbabilityTheory.ChenStein
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

/-- A biased coin: heads (`true`) with probability `1/10`. -/
private noncomputable def P : Measure Bool :=
  (10 : ℝ≥0∞)⁻¹ • Measure.dirac true + (9 * (10 : ℝ≥0∞)⁻¹) • Measure.dirac false

private instance instIsProbabilityMeasureP : IsProbabilityMeasure P where
  measure_univ := by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    calc (10 : ℝ≥0∞)⁻¹ + 9 * 10⁻¹ = 10 * 10⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The mean of a variable with values in `ℕ` on the coin, as a real number, is the real value of
`pr`. -/
private theorem integral_eq_pr {I : Type*} (X : I → Bool → ℕ) (a : I) :
    ∫ ω, (X a ω : ℝ) ∂P = (pr P X a).toReal := by
  rw [pr, ← integral_toReal (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun ω => ENNReal.natCast_lt_top _)]
  simp

/-! ### One indicator, heads, with the whole index set as its neighbourhood -/

private def X (_ : Unit) (ω : Bool) : ℕ := if ω then 1 else 0

private def B (_ : Unit) : Set Unit := Set.univ

private theorem pr_eq (a : Unit) : pr P X a = (10 : ℝ≥0∞)⁻¹ := by
  simp [pr, P, X, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private theorem setting : BernoulliSetting P X B where
  nonempty := inferInstance
  measurable a := measurable_of_countable (X a)
  le_one a ω := by cases ω <;> simp [X]
  pos a := by
    change 0 < pr P X a
    rw [pr_eq]
    simp
  sum_ne_top := by
    change (∑' a : Unit, pr P X a) ≠ ⊤
    rw [tsum_fintype]
    simp [pr_eq]
  mem _ := Set.mem_univ _

/-! Here `b₁ = p² = 1/100`, while `b₂ = 0` (no neighbour besides the index itself) and `b₃ = 0`
(nothing lies outside the neighbourhood, so the conditional mean of `X - p` is its mean, `0`). -/

private theorem b₁_eq : b₁ P X B = (10 : ℝ≥0∞)⁻¹ * 10⁻¹ := by
  simp [b₁, B, pr_eq, tsum_fintype]

private theorem b₂_eq : b₂ P X B = 0 := by
  simp [b₂, B]

private theorem b₃_eq : b₃ P X B = 0 := by
  have hσ : outsideSigma X B () = ⊥ := by simp [outsideSigma, B]
  have hmean : ∫ ω, ((X () ω : ℝ) - (pr P X ()).toReal) ∂P = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_eq_pr,
      probReal_univ, one_smul, sub_self]
  simp only [b₃, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, hσ, condExp_bot,
    hmean]
  simp

/-- **Theorem 2** on this example: the law of the indicator, a process with one coordinate, and
the Poisson law of mean `1/10` are within total variation `2 (2/100) = 1/25`. -/
example : ENNReal.ofReal (tvDist (P.map fun ω a => X a ω)
    (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal)) ≤
      4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have h := tvDist_process_le P X B setting
  rw [b₁_eq, b₂_eq, b₃_eq] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ### Two indicators, one of which never occurs

The second indicator has mean `0`, which the dependent Bernoulli setting excludes; the general
form `tvDist_process_le_of_countable` still applies. -/

private def X₂ (a ω : Bool) : ℕ := if a && ω then 1 else 0

private def B₂ (a : Bool) : Set Bool := {a}

private theorem pr₂_true : pr P X₂ true = (10 : ℝ≥0∞)⁻¹ := by
  simp [pr, P, X₂, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private theorem pr₂_false : pr P X₂ false = 0 := by
  simp [pr, X₂]

example : ¬ BernoulliSetting P X₂ B₂ := fun h => by
  have := h.pos false
  rw [show ∫⁻ ω, (X₂ false ω : ℝ≥0∞) ∂P = pr P X₂ false from rfl, pr₂_false] at this
  exact lt_irrefl _ this

private theorem b₁₂_eq : b₁ P X₂ B₂ = (10 : ℝ≥0∞)⁻¹ * 10⁻¹ := by
  simp [b₁, B₂, pr₂_true, pr₂_false, tsum_fintype]

private theorem b₂₂_eq : b₂ P X₂ B₂ = 0 := by
  simp [b₂, B₂]

private theorem b₃₂_eq : b₃ P X₂ B₂ = 0 := by
  -- Outside the neighbourhood of `true` lies only the indicator that never occurs.
  have hσ : outsideSigma X₂ B₂ true = ⊥ := by
    have hX : X₂ false = fun _ => 0 := by
      funext ω
      simp [X₂]
    simp [outsideSigma, B₂, hX]
  have hmean : ∫ ω, ((X₂ true ω : ℝ) - (pr P X₂ true).toReal) ∂P = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_eq_pr,
      probReal_univ, one_smul, sub_self]
  have hzero : (fun ω => (X₂ false ω : ℝ) - (pr P X₂ false).toReal) = 0 := by
    funext ω
    simp [X₂, pr₂_false]
  simp only [b₃, tsum_fintype, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hσ, condExp_bot, hmean, hzero,
    condExp_zero]
  simp

/-- The general form on this example: the same bound `1/25` holds. -/
example : ENNReal.ofReal (tvDist (P.map fun ω a => X₂ a ω)
    (Measure.infinitePi fun a => poissonMeasure (pr P X₂ a).toNNReal)) ≤
      4 * ((10 : ℝ≥0∞)⁻¹ * 10⁻¹) := by
  have h := tvDist_process_le_of_countable P X₂ B₂ (fun a => measurable_of_countable (X₂ a))
    (fun a ω => by cases a <;> cases ω <;> simp [X₂])
    (by rw [tsum_fintype]; simp [pr₂_true, pr₂_false]) (fun a => Set.mem_singleton a)
  rw [b₁₂_eq, b₂₂_eq, b₃₂_eq] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end MathlibExtTest.Probability.ChenSteinPoissonProcess
