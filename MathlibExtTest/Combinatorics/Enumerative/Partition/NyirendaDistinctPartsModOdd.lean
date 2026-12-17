/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.NyirendaDistinctPartsModOdd

/-! Regression tests for Nyirenda's identity for distinct parts modulo an odd number. -/

namespace MetaMathlibExt

-- `r = 1`, `n = 5`: `2 * 5 = 2 * (3 * 2 - 1)` is of the form `j * (3 * j - 1)` with `j = 2`.
example : ∑ p ∈ (Nat.Partition.distincts 5).filter (fun p => ∀ a ∈ p.parts,
    a % (2 * 1 + 1) = 0 ∨ a % (2 * 1 + 1) = 1 ∨ a % (2 * 1 + 1) = 1 + 1),
    (-1 : ℤ) ^ p.parts.card = (-1) ^ 2 :=
  (sum_distincts_mod_two_mul_add_one_neg_one_pow_card 1 5 le_rfl).1 2 (Or.inr (by decide))

-- `r = 1`, `n = 3`: `6` is not of the form `j * (3 * j ± 1)`.
example : ∑ p ∈ (Nat.Partition.distincts 3).filter (fun p => ∀ a ∈ p.parts,
    a % (2 * 1 + 1) = 0 ∨ a % (2 * 1 + 1) = 1 ∨ a % (2 * 1 + 1) = 1 + 1),
    (-1 : ℤ) ^ p.parts.card = 0 :=
  (sum_distincts_mod_two_mul_add_one_neg_one_pow_card 1 3 le_rfl).2 fun j => by
    have hj : 3 ≤ j → 6 < j * ((2 * 1 + 1) * j - 1) ∧ 6 < j * ((2 * 1 + 1) * j + 1) :=
      fun h3 =>
      ⟨lt_of_lt_of_le (by omega) (Nat.mul_le_mul h3 (by omega : 3 ≤ (2 * 1 + 1) * j - 1)),
        lt_of_lt_of_le (by omega) (Nat.mul_le_mul h3 (by omega : 3 ≤ (2 * 1 + 1) * j + 1))⟩
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> omega
    · have := hj h
      omega

end MetaMathlibExt
