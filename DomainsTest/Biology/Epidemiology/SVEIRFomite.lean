/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SVEIRFomite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Numerical tests and infection-free solutions for the SVEIR fomite model. -/

namespace DomainsTest.Biology.Epidemiology.SVEIRFomite

open Domains.Biology.Epidemiology.SVEIRFomite

private noncomputable def params : Parameters where
  n := 1
  κ := 1
  Λ := 7 / 2
  μ := 1
  σ := 1
  η := 1
  p := 1 / 2
  β₁ := 2
  β₂ := 1
  α₁ := 2
  α₂ := 1
  ξ := 1
  γ := 1
  d := 1
  φ := 1
  ω := 1

example : S₀ params = 2 := by norm_num [params, S₀, demographicDenominator]

example : V₀ params = 1 := by norm_num [params, V₀, demographicDenominator]

example : Rc params = 5 / 3 := by
  norm_num [params, Rc, directExposureCoefficient, environmentalExposureCoefficient,
    S₀, V₀, demographicDenominator]

example : Rc { params with n := 2 } = 5 / 6 := by
  norm_num [params, Rc, directExposureCoefficient, S₀, V₀, demographicDenominator]

example : Rc { params with σ := 0 } = 7 / 3 := by
  norm_num [params, Rc, directExposureCoefficient, environmentalExposureCoefficient,
    S₀, V₀, demographicDenominator]

private theorem const_dfe : IsSolution params
    (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) :=
  (isSolution_const_iff (by decide) (by norm_num [params, demographicDenominator])).2
    ⟨by norm_num [params, S₀, demographicDenominator],
      by norm_num [params, V₀, demographicDenominator]⟩

example : (2 : ℝ) + 0 + 0 + 1 ≤ (7 / 2) / 1 ∧ (0 : ℝ) ≤ 1 * (7 / 2) / (1 * 1) :=
  const_dfe.bounds (by norm_num [params]) (by norm_num [params]) (by norm_num [params])
    (by norm_num [params]) (by norm_num [params]) (by intros; norm_num)
    (by norm_num [params]) (by norm_num [params]) (t := 3) (by norm_num)

example :
    ∃ z ∈ spectrum ℂ ((jacobianAtDiseaseFree params).map (algebraMap ℝ ℂ)), 0 < z.re := by
  apply jacobian_exists_re_pos
  all_goals norm_num [params, Rc, directExposureCoefficient, environmentalExposureCoefficient,
    S₀, V₀, demographicDenominator]

example : (jacobianAtDiseaseFree { params with n := 2 }).IsHurwitz := by
  apply (jacobian_isHurwitz_iff (P := { params with n := 2 })
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mpr
  all_goals norm_num [params, Rc, directExposureCoefficient, environmentalExposureCoefficient,
    S₀, V₀, demographicDenominator]

-- At exponent zero the algebraic candidate is not an equilibrium: its exposed rate is nonzero.
example :
    vectorField { params with n := 0 } (diseaseFreeState { params with n := 0 }) (.inl 0) =
      (5 : ℝ) / 2 := by
  norm_num [params, vectorField, diseaseFreeState, hill, S₀, V₀, demographicDenominator]

-- For these parameters the demographic block sends `(1, 2)` to `(-3/2, -3)`.
private noncomputable def relaxingParams : Parameters :=
  { params with n := 2, Λ := 15 / 4, p := 3 / 4 }

private noncomputable def relaxingS (b t : ℝ) : ℝ := 2 + b * Real.exp (-(3 / 2) * t)

private noncomputable def relaxingV (b t : ℝ) : ℝ := 1 + 2 * b * Real.exp (-(3 / 2) * t)

private noncomputable def relaxingState (b t : ℝ) : Fin 3 ⊕ Fin 2 → ℝ :=
  Sum.elim ![0, 0, 0] ![relaxingS b t, relaxingV b t]

private theorem relaxing_isSolution (b : ℝ) :
    IsSolution relaxingParams (relaxingS b) (fun _ => 0) (fun _ => 0)
      (relaxingV b) (fun _ => 0) := by
  refine ⟨by decide, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · have hexp := ((hasDerivAt_id t).const_mul (-(3 / 2) : ℝ)).exp
    exact ((hexp.const_mul b).const_add 2).congr_deriv (by
      norm_num [relaxingParams, params, relaxingS, relaxingV, hill]; ring)
  · simpa [relaxingParams, params, hill] using hasDerivAt_const t (0 : ℝ)
  · simpa [relaxingParams, params] using hasDerivAt_const t (0 : ℝ)
  · have hexp := ((hasDerivAt_id t).const_mul (-(3 / 2) : ℝ)).exp
    exact ((hexp.const_mul (2 * b)).const_add 1).congr_deriv (by
      norm_num [relaxingParams, params, relaxingS, relaxingV, hill]; ring)
  · simpa [relaxingParams, params] using hasDerivAt_const t (0 : ℝ)

private theorem relaxing_initial_distance {b : ℝ} (hb : 0 ≤ b) :
    ‖relaxingState b 0 - diseaseFreeState relaxingParams‖ = 2 * b := by
  have hS : S₀ relaxingParams = 2 := by
    norm_num [relaxingParams, params, S₀, demographicDenominator]
  have hV : V₀ relaxingParams = 1 := by
    norm_num [relaxingParams, params, V₀, demographicDenominator]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rcases i with i | i
    · fin_cases i <;> simp [relaxingState, diseaseFreeState, hb]
    · fin_cases i <;>
        simp [relaxingState, diseaseFreeState, relaxingS, relaxingV, hS, hV, Real.norm_eq_abs,
          abs_of_nonneg hb]
      linarith
  · simpa [relaxingState, diseaseFreeState, relaxingV, hV, Real.norm_eq_abs,
      abs_of_nonneg hb] using
        norm_le_pi_norm (relaxingState b 0 - diseaseFreeState relaxingParams) (Sum.inr 1)

-- Choose a nonzero displacement inside the radius supplied by the theorem.
example : ∃ δ K a b : ℝ, 0 < K ∧ 0 < a ∧ relaxingS b 1 < relaxingS b 0 ∧
    0 < ‖relaxingState b 0 - diseaseFreeState relaxingParams‖ ∧
    ‖relaxingState b 0 - diseaseFreeState relaxingParams‖ < δ ∧
    ∀ t, 0 ≤ t → ‖relaxingState b t - diseaseFreeState relaxingParams‖ ≤
      K * Real.exp (-(a * t)) * ‖relaxingState b 0 - diseaseFreeState relaxingParams‖ := by
  have h := globalSolution_decay (P := relaxingParams)
    (by decide) (by norm_num [relaxingParams, params]) (by norm_num [relaxingParams, params])
    (by norm_num [relaxingParams, params]) (by norm_num [relaxingParams, params])
    (by norm_num [relaxingParams, params]) (by norm_num [relaxingParams, params])
    (by norm_num [relaxingParams, params]) (by norm_num [relaxingParams, params])
    (by norm_num [relaxingParams, params])
    (by norm_num [relaxingParams, params, directExposureCoefficient,
      S₀, V₀, demographicDenominator])
    (by norm_num [relaxingParams, params, environmentalExposureCoefficient,
      S₀, V₀, demographicDenominator])
    (by norm_num [relaxingParams, params, Rc, directExposureCoefficient,
      S₀, V₀, demographicDenominator])
  obtain ⟨δ, K, a, hδ, hK, ha, hdecay⟩ := h
  let b := δ / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hdist := relaxing_initial_distance hb.le
  have hnear : ‖relaxingState b 0 - diseaseFreeState relaxingParams‖ < δ := by
    rw [hdist]; dsimp [b]; linarith
  refine ⟨δ, K, a, b, hK, ha, ?_, hdist.symm ▸ (by positivity), hnear, ?_⟩
  · have hexp : Real.exp (-(3 / 2 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simpa [relaxingS] using add_lt_add_left (mul_lt_mul_of_pos_left hexp hb) (2 : ℝ)
  · exact hdecay (relaxing_isSolution b) hnear

end DomainsTest.Biology.Epidemiology.SVEIRFomite
