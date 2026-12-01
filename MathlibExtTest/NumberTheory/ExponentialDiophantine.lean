/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExponentialDiophantine

open MathlibExt.NumberTheory.ExponentialDiophantineWanted

-- With p = 7 and a = 6, an odd y gives 20, strictly between the squares 16 and 25.
example (z : ℕ) : 7 ^ 1 + (7 + 6) ^ 1 ≠ z ^ 2 := by
  have hlo : 4 ^ 2 < 7 ^ 1 + (7 + 6) ^ 1 := by decide
  have hhi : 7 ^ 1 + (7 + 6) ^ 1 < 5 ^ 2 := by decide
  intro h
  obtain hz | hz : z ≤ 4 ∨ 5 ≤ z := by omega
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hz 2)) (h ▸ hlo)
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hz 2)) (h ▸ hhi)

-- An even y gives 176, strictly between the squares 169 and 196.
example (z : ℕ) : 7 ^ 1 + (7 + 6) ^ 2 ≠ z ^ 2 := by
  have hlo : 13 ^ 2 < 7 ^ 1 + (7 + 6) ^ 2 := by decide
  have hhi : 7 ^ 1 + (7 + 6) ^ 2 < 14 ^ 2 := by decide
  intro h
  obtain hz | hz : z ≤ 13 ∨ 14 ≤ z := by omega
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hz 2)) (h ▸ hlo)
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hz 2)) (h ▸ hhi)

example (z : ℕ) : 7 ^ 1 + (7 + 6) ^ 2 ≠ z ^ 2 := by
  have hcast : ((6 : ℤ) : ZMod 7) = -1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hleg : legendreSym 7 6 = -1 := by
    rw [legendreSym.eq_neg_one_iff, hcast, ZMod.exists_sq_eq_neg_one_iff]
    decide
  exact pow_add_pow_ne_sq_of_legendreSym 7 6 (by decide) (by decide) (by decide)
    (by decide) hleg 1 2 z (by decide) (by decide)
