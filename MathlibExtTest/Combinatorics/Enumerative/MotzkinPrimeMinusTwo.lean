/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP

open MetaMathlibExt

/-- Count walks from a given height to zero in the specified number of steps, with flat, up and
legal down steps. This computes the fixtures without the coefficient formula or congruence. -/
private def walksToZero : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => walksToZero n h + walksToZero n (h + 1) +
      (if h = 0 then 0 else walksToZero n (h - 1))

-- These fixtures cover the prime two and all three residue classes modulo three.
example : walksToZero 0 0 % 2 = 1 ∧ walksToZero 1 0 % 3 = 1 ∧
    walksToZero 3 0 % 5 = 4 ∧ walksToZero 5 0 = 21 ∧ walksToZero 5 0 % 7 = 0 := by decide

example : ¬ Int.ModEq 2 (generalizedMotzkin 1 1 0) 0 := by
  intro h
  exact (by decide : ¬ Nat.ModEq 3 2 1)
    ((prime_dvd_motzkin_prime_minus_two_iff 2 (by decide)).mp h)

example : ¬ Int.ModEq 3 (generalizedMotzkin 1 1 1) 0 := by
  intro h
  exact (by decide : ¬ Nat.ModEq 3 3 1)
    ((prime_dvd_motzkin_prime_minus_two_iff 3 (by decide)).mp h)

example : ¬ Int.ModEq 5 (generalizedMotzkin 1 1 3) 0 := by
  intro h
  exact (by decide : ¬ Nat.ModEq 3 5 1)
    ((prime_dvd_motzkin_prime_minus_two_iff 5 (by decide)).mp h)

example : Int.ModEq 7 (generalizedMotzkin 1 1 5) 0 :=
  (prime_dvd_motzkin_prime_minus_two_iff 7 (by decide)).mpr (by decide)
