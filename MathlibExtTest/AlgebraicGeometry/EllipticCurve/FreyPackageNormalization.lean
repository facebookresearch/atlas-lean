/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.FreyPackageNormalization

/-!
# Tests for Fermat-solution normalization

The concrete fixtures use exponent `1` to check the normalization arithmetic on nonzero
solutions. They are not Frey packages, which require a prime exponent at least `5`.
-/

-- Dividing (6, 8, 14) by gcd(6, 8) = 2 leaves the primitive solution (3, 4, 7).
example : Int.gcd 6 8 = 2 ∧ (6 : ℤ) + 8 = 14 ∧
    (6 / 2 : ℤ) = 3 ∧ (8 / 2 : ℤ) = 4 ∧ (14 / 2 : ℤ) = 7 ∧
    Int.gcd 3 4 = 1 ∧ (3 : ℤ) ≠ 0 ∧ (4 : ℤ) ≠ 0 ∧ (7 : ℤ) ≠ 0 ∧
    (3 : ℤ) + 4 = 7 ∧ ((3 : ℤ) : ZMod 4) = 3 ∧ ((4 : ℤ) : ZMod 2) = 0 := by
  decide

-- If the first entry is even, swapping the first two puts it in the second slot.
example : (2 : ℤ) + 3 = 5 ∧ Even (2 : ℤ) ∧ Odd (3 : ℤ) ∧
    Int.gcd 3 2 = 1 ∧ (3 : ℤ) + 2 = 5 ∧
    ((3 : ℤ) : ZMod 4) = 3 ∧ ((2 : ℤ) : ZMod 2) = 0 := by
  decide

-- If both entries are odd, (3, 5, 8) becomes (3, -8, -5).
example : (3 : ℤ) + 5 = 8 ∧ Odd (3 : ℤ) ∧ Odd (5 : ℤ) ∧
    Int.gcd 3 (-8) = 1 ∧ (3 : ℤ) + (-8) = -5 ∧
    ((3 : ℤ) : ZMod 4) = 3 ∧ ((-8 : ℤ) : ZMod 2) = 0 := by
  decide

-- Negating (5, 2, 7) changes the first entry from residue 1 to residue 3 modulo 4.
example : (5 : ℤ) + 2 = 7 ∧ ((5 : ℤ) : ZMod 4) = 1 ∧
    Int.gcd (-5) (-2) = 1 ∧ (-5 : ℤ) + (-2) = -7 ∧
    ((-5 : ℤ) : ZMod 4) = 3 ∧ ((-2 : ℤ) : ZMod 2) = 0 := by
  decide

-- At the first allowed exponent, a client can extract the package's congruences.
example (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ^ 5 + b ^ 5 = c ^ 5) :
    ∃ P : FreyPackage, (P.a : ZMod 4) = 3 ∧ (P.b : ZMod 2) = 0 := by
  obtain ⟨P⟩ := FreyPackage.exists_of_fermat_counterexample a b c ha hb hc 5 (by decide) le_rfl h
  exact ⟨P, P.ha4, P.hb2⟩
