/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KamanoLandenPolylogCoefficients

/-! # Tests for the generalized Landen connection formula -/

namespace MathlibExtTest.KamanoLandenConnection

open MetaMathlibExt PowerSeries

private noncomputable def data : LandenData :=
  ⟨1, 4, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1⟩

private noncomputable def substitution : ℝ⟦X⟧ := -(X * mk fun m => (data.c₀ - data.d₀) ^ m)

-- The two contributions in degree two come from the linear and quadratic terms of `f`.
private theorem coeff_two_subst {φ : ℝ⟦X⟧} (hφ : constantCoeff φ = 0) (f : ℝ⟦X⟧) :
    coeff 2 (subst φ f) = coeff 1 f * coeff 2 φ + coeff 2 f * (coeff 1 φ) ^ 2 := by
  have hs := HasSubst.of_constantCoeff_zero' hφ
  have hconst (p : ℝ⟦X⟧) : constantCoeff (subst φ p) = constantCoeff p :=
    (constantCoeff_subst_of_constantCoeff_zero (S := ℝ) hφ p).trans (by simp)
  have hlinear (p : ℝ⟦X⟧) : coeff 1 (subst φ p) = coeff 1 p * coeff 1 φ := by
    have h := congrArg constantCoeff (derivative_subst (f := p) hs)
    simpa [map_mul, hconst, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] using h
  have h := congrArg (coeff 1) (derivative_subst (f := f) hs)
  change coeff 1 (derivative (subst φ f)) = coeff 1 (subst φ (derivative f) * derivative φ) at h
  rw [coeff_one_mul, hlinear, hconst] at h
  norm_num [← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at h
  linear_combination (1 / 2 : ℝ) * h

-- By (6), the first two coefficients on the original data are 5 and 15/2. The substitution
-- has coefficients -1 and -3, giving 5 * (-3) + 15/2 = -15/2 in degree two.
example : coeff 2 (subst substitution (generalizedMultiplePolylog data 1 1 [1])) = -(15 / 2) := by
  rw [coeff_two_subst (by simp [substitution]), coeff_generalizedMultiplePolylog_one,
    coeff_generalizedMultiplePolylog_one]
  norm_num [substitution, data, coeff_succ_X_mul]

-- On transformed data the bottom row of g₀ is (-1, -4), so (6) gives (1 - 16)/2 = -15/2.
example : coeff 2 (generalizedMultiplePolylog data.tilde 1 1 [1]) = -(15 / 2) := by
  rw [coeff_generalizedMultiplePolylog_one_tilde]
  norm_num [data]

-- Client example: the theorem supplies the type of the weights on the transformed data.
example :=
  show subst substitution (generalizedMultiplePolylog data 1 1 [1]) = _ from by
    have hD : ∀ i, data.a i * data.d i - data.b i * data.c i ≠ 0 := by
      intro i
      change (1 : ℝ) * 1 - 0 * 0 ≠ 0
      norm_num
    simpa only [substitution, Composition.single_blocks] using
      generalizedMultiplePolylog_landen_connection data hD 1 1 (Composition.single 1 Nat.one_pos)

end MathlibExtTest.KamanoLandenConnection
