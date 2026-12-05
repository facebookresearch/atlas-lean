/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.LastDigit

/-! # Tests for the last repetend digit and short repetend tables -/

open MetaMathlibExt

-- The smallest allowed modulus gives order one for the base 3.
example : 3 ^ (orderOf (3 : ZMod 2) - 1 + 1) / 2 % 3 ≠ 0 :=
  repetend_last_digit_ne_zero 2 3 (by decide) (by decide) (by decide)

-- The base-3 repetend of 1/8 is 01: an initial zero does not force a final zero.
example : 3 ^ (orderOf (3 : ZMod 8) - 1 + 1) / 8 % 3 = 1 := by
  have horder : orderOf (3 : ZMod 8) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    decide
  rw [horder]
  decide

-- The base-10 repetend of 1/7 ends in 7 even though the base exceeds the modulus.
example : 10 ^ (orderOf (10 : ZMod 7) - 1 + 1) / 7 % 10 = 7 := by
  have horder : orderOf (10 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (by decide : 0 < 6)]
    decide
  rw [horder]
  decide

-- The order-two bases modulo 8 are 3, 5 and 7.
private theorem rows_eight :
    ((Finset.Ico 1 8).filter fun b => Nat.Coprime b 8 ∧ orderOf (b : ZMod 8) = 2) =
      {3, 5, 7} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 8)) (by decide : 0 < 2)]
  decide

-- Long division gives the three rows 01, 03 and 06 in bases 3, 5 and 7, respectively.
example :
    let B := (Finset.Ico 1 8).filter fun b => Nat.Coprime b 8 ∧ orderOf (b : ZMod 8) = 2
    (B.val.map fun b => b ^ (0 + 1) / 8 % b) = {0, 0, 0} ∧
      (B.val.map fun b => b ^ (1 + 1) / 8 % b) = {1, 3, 6} := by
  dsimp only
  rw [rows_eight]
  decide

example :
    let B := (Finset.Ico 1 8).filter fun b => Nat.Coprime b 8 ∧ orderOf (b : ZMod 8) = 2
    (B.val.map fun b => b ^ (1 + 1) / 8 % b) ≠ B.val.map fun b => b ^ (0 + 1) / 8 % b :=
  repetend_columns_ne_of_le_two 8 2 (by decide) (by rw [rows_eight]; decide)
    1 (by decide) 0 (by decide) (by decide)

-- The only base of order two modulo 3 is 2.
private theorem rows_three :
    ((Finset.Ico 1 3).filter fun b => Nat.Coprime b 3 ∧ orderOf (b : ZMod 3) = 2) = {2} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 3)) (by decide : 0 < 2)]
  decide

-- In base 2, the repetend of 1/3 is 01, so the one-row columns are {0} and {1}.
example :
    let B := (Finset.Ico 1 3).filter fun b => Nat.Coprime b 3 ∧ orderOf (b : ZMod 3) = 2
    (B.val.map fun b => b ^ (0 + 1) / 3 % b) = {0} ∧
      (B.val.map fun b => b ^ (1 + 1) / 3 % b) = {1} := by
  dsimp only
  rw [rows_three]
  decide

example :
    let B := (Finset.Ico 1 3).filter fun b => Nat.Coprime b 3 ∧ orderOf (b : ZMod 3) = 2
    (B.val.map fun b => b ^ (0 + 1) / 3 % b) ≠ B.val.map fun b => b ^ (1 + 1) / 3 % b :=
  repetend_columns_ne_of_card_eq_one_or_three 3 2 (Or.inl (by rw [rows_three]; decide))
    0 (by decide) 1 (by decide) (by decide)

example :
    let B := (Finset.Ico 1 8).filter fun b => Nat.Coprime b 8 ∧ orderOf (b : ZMod 8) = 2
    (B.val.map fun b => b ^ (0 + 1) / 8 % b) ≠ B.val.map fun b => b ^ (1 + 1) / 8 % b :=
  repetend_columns_ne_of_card_eq_one_or_three 8 2 (Or.inr (by rw [rows_eight]; decide))
    0 (by decide) 1 (by decide) (by decide)
