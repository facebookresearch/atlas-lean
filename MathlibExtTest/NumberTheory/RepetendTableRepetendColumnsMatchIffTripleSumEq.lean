/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnsMatchIffTripleSumEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Class B matched columns of repetend tables

Matching and non-matching tables exercise both column pairs and both implications.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 4.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsMatchIffTripleSumEq

open MetaMathlibExt

private lemma order_nineteen : orderOf (19 : ZMod 199) = 18 := by
  rw [orderOf_eq_iff (by decide : 0 < 18)]
  decide

private lemma rows_matching :
    ((Finset.Ico 1 199).filter fun c => Nat.Coprime c 199 ∧ orderOf (c : ZMod 199) = 18) =
      {19, 21, 24, 37, 141, 156} := by
  rw [Finset.filter_congr fun (c : ℕ) _ => and_congr_right_iff.mpr fun _ =>
    orderOf_eq_iff (x := (c : ZMod 199)) (by decide : 0 < 18)]
  decide

example :
    let B := (Finset.Ico 1 199).filter fun c => Nat.Coprime c 199 ∧ orderOf (c : ZMod 199) = 18
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / 199 % c
    C 3 = C 6 ∧ C 12 = C 15 := by
  exact (repetend_columns_match_iff_triple_sum_eq 199 1 1 19 (by norm_num) (by decide)
    (by decide) (by decide) order_nineteen).mp (by
      intro i hi hicop
      interval_cases i <;> norm_num [Nat.coprime_iff_gcd_eq_one] at hicop
      all_goals norm_num)

example : ∀ i < 18, Nat.Coprime i 18 →
    (19 ^ i % 199 + 19 ^ (i + 6) % 199 + 19 ^ (i + 12) % 199) / 199 = 1 := by
  apply (repetend_columns_match_iff_triple_sum_eq 199 1 1 19 (by norm_num) (by decide)
    (by decide) (by decide) order_nineteen).mpr
  change
    let B := (Finset.Ico 1 199).filter fun c => Nat.Coprime c 199 ∧ orderOf (c : ZMod 199) = 18
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / 199 % c
    C 3 = C 6 ∧ C 12 = C 15
  intro B C
  dsimp only [C]
  rw [show B = {19, 21, 24, 37, 141, 156} from rows_matching]
  decide

example :
    let B := (Finset.Ico 1 19).filter fun c => Nat.Coprime c 19 ∧ orderOf (c : ZMod 19) = 18
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / 19 % c
    ¬ (C 3 = C 6 ∧ C 12 = C 15) := by
  have horder : orderOf (2 : ZMod 19) = 18 := by
    rw [orderOf_eq_iff (by decide : 0 < 18)]
    decide
  apply (repetend_columns_match_iff_triple_sum_eq 19 1 1 2 (by norm_num) (by decide)
    (by decide) (by decide) horder).not.mp
  intro h
  have he := h 5 (by decide) (by decide)
  norm_num at he

example :
    let B := (Finset.Ico 1 (19 ^ 2)).filter fun c =>
      Nat.Coprime c (19 ^ 2) ∧ orderOf (c : ZMod (19 ^ 2)) = 18
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / (19 ^ 2) % c
    ¬ (C 3 = C 6 ∧ C 12 = C 15) := by
  have horder : orderOf (116 : ZMod (19 ^ 2)) = 18 := by
    rw [orderOf_eq_iff (by decide : 0 < 18)]
    decide
  apply (repetend_columns_match_iff_triple_sum_eq 19 2 1 116 (by norm_num) (by decide)
    (by decide) (by decide) horder).not.mp
  intro h
  have he := h 1 (by decide) (by decide)
  norm_num at he

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsMatchIffTripleSumEq
