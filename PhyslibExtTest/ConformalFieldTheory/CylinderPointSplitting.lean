/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ConformalFieldTheory.CylinderPointSplitting
import Mathlib.Tactic.NormNum

/-!
# Cylinder point-splitting conventions

The spatial-cylinder coordinate `z = exp(-i w)` corresponds to `a = -i`. The chiral
scalar vacuum correction is then positive, while the sum of the two chiral contributions to the
Hamiltonian density is negative. These examples check that convention and the dependence
on coordinate scale. They concern the formal current kernel specified by the library module.
-/

@[expose] public section

namespace PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting

open PowerSeries _root_.ConformalFieldTheory

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) = 1 / 24 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [neg_sq, Complex.I_sq]

example : -((1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) +
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I))) = -1 / 12 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [neg_sq, Complex.I_sq]

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-2 * Complex.I)) = 1 / 6 := by
  rw [half_constantCoeff_currentRegularPart]
  norm_num [mul_pow, Complex.I_sq]

-- Zero scale is a regular formal extension, not an invertible coordinate change.
example : cylinderCurrent 0 = 1 := by
  simp [cylinderCurrent, scaledExp, rescale_zero_apply, reducedExp_constantCoeff]

-- A vanishing linear coefficient forces the power-series inverse to be zero.
example : schwarzian ((X : PowerSeries ℂ) ^ 2) = 0 := by
  have hc : constantCoeff (derivative ((X : PowerSeries ℂ) ^ 2)) = 0 := by
    simp [derivative_X_pow]
  have hi : (derivative ((X : PowerSeries ℂ) ^ 2))⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr hc
  simp [schwarzian, hi]

-- Translating the plane coordinate leaves the formal derivative expression unchanged.
example : schwarzian (exp ℂ) = schwarzian expMinusOne := by
  simp only [schwarzian, derivative_expMinusOne, derivative_exp]

#print axioms ConformalFieldTheory.cylinderCurrent_coeff_two
#print axioms ConformalFieldTheory.currentRegularPart_constantCoeff
#print axioms ConformalFieldTheory.schwarzian
#print axioms ConformalFieldTheory.cylinderCurrent_mul_denominator
#print axioms ConformalFieldTheory.cylinderCurrent_eq
#print axioms ConformalFieldTheory.half_constantCoeff_currentRegularPart
#print axioms ConformalFieldTheory.schwarzian_expMinusOne
#print axioms ConformalFieldTheory.half_constantCoeff_currentRegularPart_eq_schwarzian

end PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting
