/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinConditionalMeans
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Probability.ChenSteinConditionalMeans

open MeasureTheory
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

private noncomputable def P : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private instance : IsProbabilityMeasure P where
  measure_univ := by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

-- Outside index 0 the two coordinates switch between (0, 1) and (1, 0).
private def X (a : Fin 3) (ω : Bool) : ℕ :=
  if (if a = 2 then !ω else ω) then 1 else 0

private def B (a : Fin 3) : Set (Fin 3) := {a}

private theorem pr_eq (a : Fin 3) : pr P X a = (2 : ℝ≥0∞)⁻¹ := by
  simp only [pr, P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  by_cases ha : a = 2 <;> simp [X, ha, smul_eq_mul]

private theorem setting : BernoulliSetting P X B where
  nonempty := inferInstance
  measurable a := measurable_of_countable (X a)
  le_one a ω := by by_cases ha : a = 2 <;> cases ω <;> simp [X, ha]
  pos a := by
    change 0 < pr P X a
    rw [pr_eq]
    simp
  sum_ne_top := by
    change (∑' a : Fin 3, pr P X a) ≠ ⊤
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun a _ => by rw [pr_eq]; simp
  mem _ := Set.mem_singleton _

example : b₃' P X B ≤ b₃ P X B := b₃'_le_b₃ P X B setting

-- The total outside count is always one, so it cannot distinguish the two outcomes.
private theorem outsideCountSigma : outsideSumSigma X B 0 = ⊥ := by
  classical
  have hcount (ω : Bool) : (∑' b : ((B 0)ᶜ : Set (Fin 3)), (X b ω : ℕ∞)) = 1 := by
    rw [tsum_subtype ((B 0)ᶜ : Set (Fin 3)) (fun b => (X b ω : ℕ∞)), tsum_fintype]
    cases ω <;> simp [Fin.sum_univ_three, Set.indicator, B, X]
  simp only [outsideSumSigma, hcount, MeasurableSpace.comap_const]

-- The full outside information distinguishes the outcomes via coordinate 1.
example : ¬ MeasurableSet[outsideSumSigma X B 0] ({false} : Set Bool) ∧
    MeasurableSet[outsideSigma X B 0] ({false} : Set Bool) := by
  constructor
  · rw [outsideCountSigma, MeasurableSpace.measurableSet_bot_iff]
    rintro (h | h)
    · have : false ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton false
      exact this
    · have : true ∈ ({false} : Set Bool) := by rw [h]; trivial
      simp at this
  · have hm : Measurable[outsideSigma X B 0] (X 1) :=
      .of_comap_le <|
        le_iSup_of_le (1 : Fin 3) (le_iSup_of_le (by simp [B] : (1 : Fin 3) ∈ (B 0)ᶜ) le_rfl)
    have hpre : X 1 ⁻¹' ({0} : Set ℕ) = {false} := by
      ext ω
      cases ω <;> simp [X]
    rw [← hpre]
    exact hm (measurableSet_singleton _)

end MathlibExtTest.Probability.ChenSteinConditionalMeans
