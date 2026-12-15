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
stress constant is then positive, while the sum of the two chiral contributions to the
Hamiltonian density is negative. These examples check that convention and the dependence
on coordinate scale. They concern the formal current kernel specified by the library module.
-/

@[expose] public section

namespace PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting

open PowerSeries _root_.ConformalFieldTheory

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) = 1 / 24 := by
  rw [freeBosonCylinderStress]
  norm_num [neg_sq, Complex.I_sq]

example : -((1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I)) +
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-Complex.I))) = -1 / 12 := by
  rw [freeBosonCylinderStress]
  norm_num [neg_sq, Complex.I_sq]

example : (1 / 2 : ℂ) * constantCoeff (currentRegularPart (-2 * Complex.I)) = 1 / 6 := by
  rw [freeBosonCylinderStress]
  norm_num [mul_pow, Complex.I_sq]

#print axioms ConformalFieldTheory.cylinderCurrent_mul_denominator
#print axioms ConformalFieldTheory.cylinderCurrent_eq
#print axioms ConformalFieldTheory.freeBosonCylinderStress
#print axioms ConformalFieldTheory.schwarzian_expMinusOne
#print axioms ConformalFieldTheory.freeBosonCylinderStress_eq_schwarzian

end PhyslibExtTest.ConformalFieldTheory.CylinderPointSplitting
