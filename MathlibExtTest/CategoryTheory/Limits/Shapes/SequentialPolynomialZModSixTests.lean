/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialLimOne
public import Mathlib.Data.ZMod.Basic

/-!
# Polynomial lim-one over a coefficient ring with zero divisors

The coefficient ring ZMod 6 has the nonzero zero divisors two and three.
Its polynomial tower still has the original nonzero alternating class.
Constant two times that class is nonzero and is killed by constant three.
The actual polynomial quotient class of one maps to the same original
lim-one and chosen native R¹lim classes through the canonical embeddings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SequentialPolynomialZModSix

abbrev R := ZMod 6
abbrev S := Polynomial R

theorem two_ne_zero : (2 : R) ≠ 0 := by decide
theorem three_ne_zero : (3 : R) ≠ 0 := by decide
theorem two_mul_three_zero : (2 : R) * 3 = 0 := by decide

theorem originalClass_ne_zero : SequentialPolynomial.rawClass R ≠ 0 :=
  SequentialPolynomial.rawClass_ne_zero R

/-- Constant two is detected by the actual original class, despite being a zero divisor. -/
theorem constant_two_class_ne_zero :
    Polynomial.C (2 : R) • SequentialPolynomial.rawClass R ≠ 0 := by
  intro hz
  exact two_ne_zero ((SequentialPolynomial.constant_smul_rawClass_eq_zero_iff R 2).mp hz)

theorem constant_three_kills_two :
    Polynomial.C (3 : R) • (Polynomial.C (2 : R) • SequentialPolynomial.rawClass R) = 0 := by
  simp only [smul_smul, ← Polynomial.C_mul, show (3 : R) * 2 = 0 by decide,
    Polynomial.C_0, zero_smul]

/-- This is the ORIGINAL native polynomial-ideal quotient class of one. -/
def quotientOne : SequentialPolynomial.quotientModule R := Submodule.Quotient.mk (1 : S)

theorem quotientOne_readout :
    (SequentialPolynomial.quotientToLimOne R).hom quotientOne =
      SequentialPolynomial.rawClass R := by
  simpa only [quotientOne, one_smul] using SequentialPolynomial.quotientToLimOne_mk R (1 : S)

theorem quotientOne_ne_zero : quotientOne ≠ 0 := by
  intro hz
  apply originalClass_ne_zero
  rw [← quotientOne_readout, hz, map_zero]

/-- The SAME native quotient class maps to the computed R¹lim class. -/
theorem quotientOne_rightDerived :
    (SequentialPolynomial.quotientToRightDerived R).hom quotientOne =
      SequentialPolynomial.derivedClass R := by
  change (SequentialPolynomial.derivedOneChart R).inv.hom
    ((SequentialPolynomial.quotientToLimOne R).hom quotientOne) = _
  simp only [SequentialPolynomial.derivedClass, quotientOne_readout]

theorem derived_constant_two_ne_zero :
    Polynomial.C (2 : R) • SequentialPolynomial.derivedClass R ≠ 0 := by
  intro hz
  have h := congrArg (SequentialPolynomial.derivedOneChart R).hom.hom hz
  apply constant_two_class_ne_zero
  simpa only [map_smul, SequentialPolynomial.derivedClass_readout, map_zero] using h

end MathlibExtTest.SequentialPolynomialZModSix
