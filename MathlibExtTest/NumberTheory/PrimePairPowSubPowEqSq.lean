/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairPowSubPowEqSq

open MetaMathlibExt

-- The exceptional prime has both a positive solution and a zero-exponent solution.
example : (5 : ℤ) ^ 2 - 3 ^ 2 = 4 ^ 2 :=
  (prime_pair_pow_sub_pow_eq_sq_iff (p := 3) (by decide) (by decide) (by decide) 2 2 4).2
    (Or.inr (Or.inl rfl))

example : (5 : ℤ) ^ 1 - 3 ^ 0 = 2 ^ 2 :=
  (prime_pair_pow_sub_pow_eq_sq_iff (p := 3) (by decide) (by decide) (by decide) 1 0 2).2
    (Or.inr (Or.inr ⟨1, rfl, rfl, rfl, rfl⟩))

-- A second prime pair realizes the parametric family, not the exceptional case.
example : (37 : ℤ) ^ 1 - 19 ^ 0 = 6 ^ 2 :=
  (prime_pair_pow_sub_pow_eq_sq_iff (p := 19) (by decide) (by decide) (by decide) 1 0 6).2
    (Or.inr (Or.inr ⟨3, rfl, rfl, rfl, rfl⟩))

example (x z : ℕ) (hx : 2 ≤ x) : (37 : ℤ) ^ x - 19 ^ 0 ≠ (z : ℤ) ^ 2 := by
  intro h
  have hs := (prime_pair_pow_sub_pow_eq_sq_iff (p := 19) (by decide) (by decide)
    (by decide) x 0 z).1 h
  simp only [Prod.mk.injEq] at hs
  rcases hs with h | h | ⟨_, _, h, _⟩ <;> omega

-- Dropping the congruence hypothesis would admit (p,x,y,z) = (37,1,1,6).
example : Nat.Prime 37 ∧ Nat.Prime 73 ∧ 37 % 4 ≠ 3 ∧ (73 : ℤ) ^ 1 - 37 ^ 1 = 6 ^ 2 := by
  decide
