/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.InverseColumns

/-! # Tests for `MathlibExt.NumberTheory.RepetendTable.InverseColumns` -/

namespace MathlibExtTest.RepetendTable.InverseColumns

open MetaMathlibExt

-- The inverse of `2` modulo `7` is `4`. The last digits of `0.001…` in base `2` and
-- `0.021…` in base `4` are both `1`.
example : 2 ^ (3 - 1) % 7 = 4 ∧ (2 ^ (3 - 1) % 7) ^ 3 / 7 % (2 ^ (3 - 1) % 7) = 1 ∧
    2 ^ 3 / 7 % 2 = 1 := by decide

example : (2 ^ (3 - 1) % 7) ^ 3 / 7 % (2 ^ (3 - 1) % 7) = 2 ^ 3 / 7 % 2 := by
  have horder : orderOf (2 : ZMod 7) = 3 := by
    rw [orderOf_eq_iff (by decide : 0 < 3)]
    decide
  exact repetend_last_column_inv_eq 7 3 2 (by decide) (by decide) horder

-- At modulus `1`, the only representative is `0` and both expressions evaluate to `0`.
example : (0 ^ (1 - 1) % 1) ^ 1 / 1 % (0 ^ (1 - 1) % 1) = 0 ∧ 0 ^ 1 / 1 % 0 = 0 := by decide

-- At base `1`, reduction modulo the base also gives zero on both sides.
example : (1 ^ (1 - 1) % 7) ^ 1 / 7 % (1 ^ (1 - 1) % 7) = 0 ∧ 1 ^ 1 / 7 % 1 = 0 := by decide

-- Test section: a concrete table. The bases of order `5` modulo `11` are `3`, `4`, `5` and `9`;
-- the order is computed through `orderOf_eq_iff`.
theorem rows_eleven :
    ((Finset.Ico 1 11).filter fun b => Nat.Coprime b 11 ∧ orderOf (b : ZMod 11) = 5) =
      {3, 4, 5, 9} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 11)) (by decide : 0 < 5)]
  decide

-- Modulo `5`, `2 * 3 ≡ 1` and `2 ^ 2 ≢ 1`, so columns `2` and `3` match.
example :
    let B := (Finset.Ico 1 11).filter fun b => Nat.Coprime b 11 ∧ orderOf (b : ZMod 11) = 5
    (B.val.map fun b => b ^ (2 + 1) / 11 % b) = B.val.map fun b => b ^ (3 + 1) / 11 % b :=
  repetend_column_eq_column_of_mul_modEq_one 11 5 2 3 (by decide) (by decide) (by decide)
    (by decide)

-- Column `2` reads `2, 1, 1, 3` down the rows and column `3` reads `1, 3, 1, 2`: the same
-- multiset in a different order.
example : ([3, 4, 5, 9].map fun b => b ^ (2 + 1) / 11 % b) = [2, 1, 1, 3] := by decide
example : ([3, 4, 5, 9].map fun b => b ^ (3 + 1) / 11 % b) = [1, 3, 1, 2] := by decide

-- Test section: boundary probes. Columns that are not inverse need not match: column `1` reads
-- `0, 1, 2, 7`, which is not column `2`.
example : ([3, 4, 5, 9].map fun b => b ^ (1 + 1) / 11 % b) = [0, 1, 2, 7] := by decide

example :
    let B := (Finset.Ico 1 11).filter fun b => Nat.Coprime b 11 ∧ orderOf (b : ZMod 11) = 5
    (B.val.map fun b => b ^ (1 + 1) / 11 % b) ≠ B.val.map fun b => b ^ (2 + 1) / 11 % b := by
  intro B
  rw [show B = {3, 4, 5, 9} from rows_eleven]
  decide

-- For `n ≤ 1` the table has no rows, and both columns are empty: first `n = 0`, then `n = 1`.
example (L j : ℕ) :
    let B := (Finset.Ico 1 0).filter fun b => Nat.Coprime b 0 ∧ orderOf (b : ZMod 0) = L
    (B.val.map fun b => b ^ (j + 1) / 0 % b) = 0 := by
  simp

example (L j : ℕ) :
    let B := (Finset.Ico 1 1).filter fun b => Nat.Coprime b 1 ∧ orderOf (b : ZMod 1) = L
    (B.val.map fun b => b ^ (j + 1) / 1 % b) = 0 := by
  simp

-- Here `2` has order `10` modulo `11`, and `3 * 7 ≡ 1 (mod 10)`. Although `x = 2` is not
-- coprime to `10`, the two digits are both `3` (from the residues `2^2 ≡ 4` and `2^6 ≡ 9`).
example : (2 ^ (2 * 3) % 11) ^ (7 + 1) / 11 % (2 ^ (2 * 3) % 11) = 3 ∧
    (2 ^ 2 % 11) ^ (3 + 1) / 11 % (2 ^ 2 % 11) = 3 := by decide

example : (2 ^ (2 * 3) % 11) ^ (7 + 1) / 11 % (2 ^ (2 * 3) % 11) =
    (2 ^ 2 % 11) ^ (3 + 1) / 11 % (2 ^ 2 % 11) := by
  have horder : orderOf (2 : ZMod 11) = 10 := by
    rw [orderOf_eq_iff (by decide : 0 < 10)]
    decide
  exact repetend_digit_pow_mul_eq_of_mul_modEq_one 11 2 10 2 3 7 (by decide) horder
    (by decide) (by decide)

-- In the order-one case `j = 0` is allowed. Both expressions reduce to zero in base `1`.
example : (5 ^ (1 * 0) % 4) ^ (2 + 1) / 4 % (5 ^ (1 * 0) % 4) = 0 ∧
    (5 ^ 1 % 4) ^ (0 + 1) / 4 % (5 ^ 1 % 4) = 0 := by decide

-- At the zero modulus both digit expressions compute to zero via natural-number division.
example : (1 ^ (2 * 3) % 0) ^ (7 + 1) / 0 % (1 ^ (2 * 3) % 0) = 0 ∧
    (1 ^ 2 % 0) ^ (3 + 1) / 0 % (1 ^ 2 % 0) = 0 := by decide

end MathlibExtTest.RepetendTable.InverseColumns
