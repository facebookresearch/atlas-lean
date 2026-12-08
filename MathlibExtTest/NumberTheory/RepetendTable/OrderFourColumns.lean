/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns

/-! # Tests for order-four repetend tables with two rows -/

open MetaMathlibExt

private theorem orderFourRows_ten :
    ((Finset.Ico 1 10).filter fun b => Nat.Coprime b 10 ∧ orderOf (b : ZMod 10) = 4) =
      {3, 7} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 10)) (by decide : 0 < 4)]
  decide

-- Long division of `1/10` in bases `3` and `7` gives `0.(0022)₃` and `0.(0462)₇`.
-- Compute the four column multisets independently and check all six comparisons.
example :
    let B := (Finset.Ico 1 10).filter fun b => Nat.Coprime b 10 ∧ orderOf (b : ZMod 10) = 4
    let cols := (List.range 4).map fun k => B.val.map fun b => b ^ (k + 1) / 10 % b
    cols = [{0, 0}, {0, 4}, {2, 6}, {2, 2}] ∧ cols.Nodup := by
  simp only [orderFourRows_ten]
  decide

example :
    let B := (Finset.Ico 1 10).filter fun b => Nat.Coprime b 10 ∧ orderOf (b : ZMod 10) = 4
    (B.val.map fun b => b ^ (1 + 1) / 10 % b) ≠ B.val.map fun b => b ^ (2 + 1) / 10 % b := by
  have h := repetend_columns_ne_of_card_two_of_four 10
  dsimp only at h
  exact h (by rw [orderFourRows_ten]; decide) 1 (by decide) 2 (by decide) (by decide)
