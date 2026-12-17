/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeWeightedThreePowers
import Mathlib.Tactic

-- Eleven is two more than a power of three, whereas seventeen is not.
example : 11 * 3 ^ 2 + 11 ^ 0 = 10 ^ 2 :=
  (Nat.prime_mul_three_pow_add_pow_eq_sq_iff (p := 11) (by decide) (by decide) (by decide)
    2 0 10).mpr (by decide)

example (x y z : ℕ) : 17 * 3 ^ x + 17 ^ y ≠ z ^ 2 := by
  intro h
  obtain ⟨_, he, _⟩ := (Nat.prime_mul_three_pow_add_pow_eq_sq_iff (p := 17) (by decide)
    (by decide) (by decide) x y z).mp h
  have H : 3 ^ x = 15 := by omega
  have hd : 5 ∣ 3 ^ x := H ▸ (by decide : 5 ∣ 15)
  exact (by decide : ¬5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow hd)

example : 2 * 3 ^ 0 + 2 ^ 1 = 2 ^ 2 := (Nat.two_mul_three_pow_add_two_pow_eq_sq_iff 0 1 2).mpr rfl
