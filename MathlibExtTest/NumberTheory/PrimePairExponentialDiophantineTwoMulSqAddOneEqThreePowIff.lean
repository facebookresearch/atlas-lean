/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff

/-!
# Tests for the solutions of $2x^2 + 1 = 3^y$

The classification gives all four concrete solutions, excludes exponent three,
and fixes every solution with $x > 2$ to $(11, 5)$.
-/

namespace MathlibExtTest.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff

example : 2 * (0 : ℕ) ^ 2 + 1 = 3 ^ 0 :=
  (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff 0 0).mpr (Or.inl rfl)

example : 2 * (1 : ℕ) ^ 2 + 1 = 3 ^ 1 :=
  (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff 1 1).mpr (Or.inr (Or.inl rfl))

example : 2 * (2 : ℕ) ^ 2 + 1 = 3 ^ 2 :=
  (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff 2 2).mpr (Or.inr (Or.inr (Or.inl rfl)))

example : 2 * (11 : ℕ) ^ 2 + 1 = 3 ^ 5 :=
  (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff 11 5).mpr (Or.inr (Or.inr (Or.inr rfl)))

example (x : ℕ) : 2 * x ^ 2 + 1 ≠ 3 ^ 3 := by
  intro h
  have hs := (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff x 3).mp h
  simp only [Prod.mk.injEq] at hs
  omega

example (x y : ℕ) (h : 2 * x ^ 2 + 1 = 3 ^ y) (hx : 2 < x) : x = 11 ∧ y = 5 := by
  have hs := (MetaMathlibExt.two_mul_sq_add_one_eq_three_pow_iff x y).mp h
  simp only [Prod.mk.injEq] at hs
  omega

end MathlibExtTest.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff
