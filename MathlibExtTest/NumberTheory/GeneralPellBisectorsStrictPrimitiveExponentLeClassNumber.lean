/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for the strictly primitive exponent bound

The fields $\mathbb{Q}(\sqrt 2)$ and $\mathbb{Q}(\sqrt 3)$ exercise both residue classes modulo $4$,
with odd primes and the ramified prime $2$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Corollary 1.
-/

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber

open MetaMathlibExt

private instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (2 : ℚ) 0)) :=
  ⟨by norm_num [QuadraticAlgebra.discr_def]⟩

private instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (3 : ℚ) 0)) :=
  ⟨by norm_num [QuadraticAlgebra.discr_def]⟩

private instance : NumberField (QuadraticAlgebra ℚ 2 0) :=
  NumberField.of_module_finite ℚ _

private instance : NumberField (QuadraticAlgebra ℚ 3 0) :=
  NumberField.of_module_finite ℚ _

example : strictPrimitiveExponent 2 7 ≤ NumberField.classNumber (QuadraticAlgebra ℚ 2 0) := by
  apply strictPrimitiveExponent_le_classNumber 2 (by norm_num)
    (show Squarefree (2 : ℤ) from (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree)
    (Or.inl (by norm_num)) (QuadraticAlgebra ℚ 2 0) (QuadraticAlgebra.finrank_eq_two _ _)
    QuadraticAlgebra.omega (by
      simpa [pow_two, Algebra.smul_def] using
        (QuadraticAlgebra.omega_mul_omega_eq_add (R := ℚ) (a := 2) (b := 0))) 7
  exact ⟨by decide, 1, Nat.one_pos, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

example : strictPrimitiveExponent 3 2 ≤ NumberField.classNumber (QuadraticAlgebra ℚ 3 0) := by
  apply strictPrimitiveExponent_le_classNumber 3 (by norm_num)
    (show Squarefree (3 : ℤ) from (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree)
    (Or.inr (by norm_num)) (QuadraticAlgebra ℚ 3 0) (QuadraticAlgebra.finrank_eq_two _ _)
    QuadraticAlgebra.omega (by
      simpa [pow_two, Algebra.smul_def] using
        (QuadraticAlgebra.omega_mul_omega_eq_add (R := ℚ) (a := 3) (b := 0))) 2
  exact ⟨by decide, 1, Nat.one_pos, 1, 1, ⟨1, 0, by norm_num⟩, by norm_num⟩

example : strictPrimitiveExponent 3 13 ≤ NumberField.classNumber (QuadraticAlgebra ℚ 3 0) := by
  apply strictPrimitiveExponent_le_classNumber 3 (by norm_num)
    (show Squarefree (3 : ℤ) from (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree)
    (Or.inr (by norm_num)) (QuadraticAlgebra ℚ 3 0) (QuadraticAlgebra.finrank_eq_two _ _)
    QuadraticAlgebra.omega (by
      simpa [pow_two, Algebra.smul_def] using
        (QuadraticAlgebra.omega_mul_omega_eq_add (R := ℚ) (a := 3) (b := 0))) 13
  exact ⟨by decide, 1, Nat.one_pos, 4, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

end MathlibExtTest.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
