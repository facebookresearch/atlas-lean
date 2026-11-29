/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SVEIRFomite

/-! Numerical tests and a disease-free solution for the SVEIR fomite model. -/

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

end DomainsTest.Biology.Epidemiology.SVEIRFomite
