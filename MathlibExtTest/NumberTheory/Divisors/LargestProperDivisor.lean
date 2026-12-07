/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Divisors.LargestProperDivisor

/-! # Tests for the largest proper divisor of a natural number -/

example : (2 : ℕ).properDivisors.max = ↑(1 : ℕ) :=
  Nat.max_properDivisors_eq_div_minFac (m := 2) (by decide)

example {p : ℕ} (hp : p.Prime) : p.properDivisors.max = ↑(1 : ℕ) :=
  (Nat.max_properDivisors_eq_coe_iff_exists_prime (by decide)).mpr
    ⟨p, hp, (one_mul p).symm, Or.inl rfl⟩

example : (3 ^ 4 : ℕ).properDivisors.max = ↑(3 ^ 3 : ℕ) :=
  (Nat.max_properDivisors_eq_coe_iff_exists_prime (by decide)).mpr
    ⟨3, Nat.prime_three, by decide, Or.inr (by decide +kernel)⟩

example : ∃ p, p.Prime ∧ 35 = 7 * p ∧ (7 = 1 ∨ p ≤ (7 : ℕ).minFac) :=
  (Nat.max_properDivisors_eq_coe_iff_exists_prime (by decide)).mp
    (Nat.max_properDivisors_eq_coe_iff.mpr ⟨by decide, by decide +kernel⟩)

example : (0 : ℕ).properDivisors.max = ⊥ := by simp
example : (1 : ℕ).properDivisors.max = ⊥ := by simp

example (d : ℕ) : (1 : ℕ).properDivisors.max ≠ ↑d :=
  fun h ↦ (by decide : ¬ 2 ≤ 1) (Nat.max_properDivisors_eq_coe_iff.mp h).1

-- A zero factor can satisfy the factorization conditions without giving a maximum.
example : (∃ p, p.Prime ∧ (0 : ℕ) = 0 * p ∧ (0 = 1 ∨ p ≤ (0 : ℕ).minFac)) ∧
    (0 : ℕ).properDivisors.max ≠ ↑(0 : ℕ) := by
  refine ⟨⟨2, Nat.prime_two, rfl, Or.inr (by decide)⟩, ?_⟩
  simp

-- The quotient 3 is prime, but 4 has a prime divisor below 3.
example : (3 : ℕ).Prime ∧ (12 : ℕ) = 4 * 3 ∧ ¬ (4 = 1 ∨ 3 ≤ (4 : ℕ).minFac) ∧
    (12 : ℕ).properDivisors.max ≠ ↑(4 : ℕ) := by
  refine ⟨Nat.prime_three, rfl, by decide, ?_⟩
  rw [Nat.max_properDivisors_eq_div_minFac (by decide)]
  decide

example : ((5 : ℕ) * 1).minFac = 5 :=
  Nat.minFac_mul_eq_left_of_prime (by decide) (Or.inl rfl)

example : ((2 : ℕ) * 0).minFac = 2 :=
  Nat.minFac_mul_eq_left_of_prime Nat.prime_two (Or.inr (by decide))
