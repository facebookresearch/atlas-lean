/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnFourNeZeroFive

/-!
# Tests for the fourth column of an order-six repetend table

Concrete tables exercise both comparison columns, both multipliers, a prime square,
and both signs of the doubled-modulus correction.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26, Lemma 39.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnFourNeZeroFive

private theorem rows_seven :
    ((Finset.Ico 1 7).filter fun b => Nat.Coprime b 7 ∧ orderOf (b : ZMod 7) = 6) =
      {3, 5} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 7)) (by decide : 0 < 6)]
  decide

private theorem rows_fourteen :
    ((Finset.Ico 1 14).filter fun b => Nat.Coprime b 14 ∧ orderOf (b : ZMod 14) = 6) =
      {3, 5} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 14)) (by decide : 0 < 6)]
  decide

private theorem rows_twenty_six :
    ((Finset.Ico 1 26).filter fun b => Nat.Coprime b 26 ∧ orderOf (b : ZMod 26) = 6) =
      {17, 23} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 26)) (by decide : 0 < 6)]
  decide

private theorem rows_forty_nine :
    ((Finset.Ico 1 49).filter fun b => Nat.Coprime b 49 ∧ orderOf (b : ZMod 49) = 6) =
      {19, 31} := by
  rw [Finset.filter_congr fun (b : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (b : ZMod 49)) (by decide : 0 < 6)]
  decide

example : ({1, 1} : Multiset ℕ) ≠ {0, 0} ∧
    ({1, 1} : Multiset ℕ) ≠ {2, 2} := by
  have h := MetaMathlibExt.repetend_column_four_ne_zero_five 7 1 1 (by decide)
    (by decide) (by decide) (Or.inl rfl)
  constructor
  · simpa [rows_seven] using h 0 (by decide)
  · simpa [rows_seven] using h 5 (by decide)

example : ({2, 3} : Multiset ℕ) ≠ {0, 0} ∧
    ({2, 3} : Multiset ℕ) ≠ {1, 1} := by
  have h := MetaMathlibExt.repetend_column_four_ne_zero_five 7 1 2 (by decide)
    (by decide) (by decide) (Or.inr rfl)
  constructor
  · simpa [rows_fourteen] using h 0 (by decide)
  · simpa [rows_fourteen] using h 5 (by decide)

example : ({5, 2} : Multiset ℕ) ≠ {0, 0} ∧
    ({5, 2} : Multiset ℕ) ≠ {15, 15} := by
  have h := MetaMathlibExt.repetend_column_four_ne_zero_five 13 1 2 (by decide)
    (by decide) (by decide) (Or.inr rfl)
  constructor
  · simpa [rows_twenty_six] using h 0 (by decide)
  · simpa [rows_twenty_six] using h 5 (by decide)

example : ({11, 11} : Multiset ℕ) ≠ {0, 0} ∧
    ({11, 11} : Multiset ℕ) ≠ {12, 12} := by
  have h := MetaMathlibExt.repetend_column_four_ne_zero_five 7 2 1 (by decide)
    (by decide) (by decide) (Or.inl rfl)
  constructor
  · simpa [rows_forty_nine] using h 0 (by decide)
  · simpa [rows_forty_nine] using h 5 (by decide)

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnFourNeZeroFive
