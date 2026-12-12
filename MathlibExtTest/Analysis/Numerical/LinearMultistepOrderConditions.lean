/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepConsistencyCharacterization
import MathlibExt.Analysis.Numerical.LinearMultistepAccuracy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regressions for uniform multistep consistency and order -/

open Finset Set

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

private noncomputable def trapezium : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] ![1 / 2, 1 / 2]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem trap_weight : trapezium.stencilWeightSum = 1 := by
  rw [trapezium, stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_two]
  norm_num

private theorem trap_nonzero : trapezium.stencilWeightSum ≠ 0 := by rw [trap_weight]; norm_num

private theorem trap_coefficients : trapezium.errorCoefficient 0 = 0 ∧
    trapezium.errorCoefficient 1 = 0 ∧ trapezium.errorCoefficient 2 = 0 ∧
    trapezium.errorCoefficient 3 = -(1 / 12 : ℝ) := by
  norm_num [trapezium, errorCoefficient, stencilMoment, coeff_rho, coeff_sigma,
    Fin.sum_univ_succ, Nat.factorial]

-- Trapezium's order is exactly two, not just at least two.
example : trapezium.HasAccuracyOrder trap_nonzero 2 ∧
    trapezium.errorCoefficient 3 = -(1 / 12 : ℝ) := by
  refine ⟨(hasAccuracyOrder_iff _ _ (by decide)).2 ⟨?_, ?_⟩, trap_coefficients.2.2.2⟩
  · intro q hq
    have h : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact trap_coefficients.1
    · exact trap_coefficients.2.1
    · exact trap_coefficients.2.2.1
  · rw [trap_coefficients.2.2.2]
    norm_num

-- On every full window of a cubic solution the defect is negative, with the expected factor.
example (h : ℝ) (hh : 0 < h) (n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) * h ≤ 1) :
    trapezium.truncationError trap_nonzero (fun x => x ^ 3) 0 1 h hh n = -(h ^ 2 / 2) := by
  have hy : IsIntegralCurveOn (fun x : ℝ => x ^ 3) (fun x _ => 3 * x ^ 2) (Icc 0 1) := by
    intro t _
    simpa using (hasDerivAt_pow 3 t).hasDerivWithinAt
  rw [truncationError_eq_rawDefect trap_nonzero zero_lt_one hh hy n (by simpa using hn),
    rawDefect, trap_weight, Fin.sum_univ_two]
  norm_num [trapezium, coeff_rho, coeff_sigma]
  apply (div_eq_iff hh.ne').2
  ring

private noncomputable def wrongSlope : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] ![2, 0]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem wrongSlope_weight : wrongSlope.stencilWeightSum = 2 := by
  rw [wrongSlope, stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_two]
  norm_num

private theorem wrongSlope_nonzero : wrongSlope.stencilWeightSum ≠ 0 := by
  rw [wrongSlope_weight]
  norm_num

-- Killing constants alone is not consistency: this method fails the affine test.
example : wrongSlope.errorCoefficient 0 = 0 ∧ wrongSlope.errorCoefficient 1 = -1 ∧
    ¬ wrongSlope.IsConsistent wrongSlope_nonzero := by
  have h : wrongSlope.errorCoefficient 0 = 0 ∧ wrongSlope.errorCoefficient 1 = -1 := by
    norm_num [wrongSlope, errorCoefficient, stencilMoment, coeff_rho, coeff_sigma,
      Fin.sum_univ_succ, Nat.factorial]
  refine ⟨h.1, h.2, fun hc => ?_⟩
  have hf := ((isConsistent_iff_errorCoefficients_zero_one _ _).1 hc).2
  rw [h.2] at hf
  norm_num at hf

private noncomputable def negativeEuler : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![2, -2] ![-2, 0]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem neg_weight : negativeEuler.stencilWeightSum = -2 := by
  rw [negativeEuler, stencilWeightSum_eq_sigma_eval_one, sigma_eval_one, Fin.sum_univ_two]
  norm_num

private theorem neg_nonzero : negativeEuler.stencilWeightSum ≠ 0 := by rw [neg_weight]; norm_num

-- Consistency uses a nonzero normalizer, not a positive one, and the root is simple.
example : negativeEuler.IsConsistent neg_nonzero ∧ negativeEuler.rho.rootMultiplicity 1 = 1 := by
  have hc : negativeEuler.IsConsistent neg_nonzero := by
    apply (isConsistent_iff_errorCoefficients_zero_one _ _).2
    norm_num [negativeEuler, errorCoefficient, stencilMoment, coeff_rho, coeff_sigma,
      Fin.sum_univ_succ, Nat.factorial]
  exact ⟨hc, rootMultiplicity_one_of_isConsistent neg_nonzero hc⟩

end MathlibExt.Analysis.Numerical.LinearMultistepData
