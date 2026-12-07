/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionPartitionCompositionSumModEqZero
import Mathlib.Tactic.NormNum

/-!
# Tests for partition composition sums vanishing modulo a prime

We apply Corollary 7 to every index congruent to `2` modulo `5` or `7`, including
positive indices beyond the first period and a representative larger than the modulus.
We also check that excluded residues fail the hypotheses and that the composition sum
does not vanish in the residue class of one.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559), Corollary 7.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionPartitionCompositionSumModEqZero

private theorem composition_five (j : ℕ) :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 2 (5 * j + 2),
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 5] := by
  apply MetaMathlibExt.partition_composition_sum_modEq_zero 5 (by decide) (by norm_num)
    2 (by norm_num [Int.ModEq])
  · intro r hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> norm_num [Int.ModEq]
  · change (5 * j + 2) % 5 = 2 % 5
    omega

private theorem composition_seven (j : ℕ) :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 4 (7 * j + 2),
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 7] := by
  apply MetaMathlibExt.partition_composition_sum_modEq_zero 7 (by decide) (by norm_num)
    2 (by norm_num [Int.ModEq])
  · intro r hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl <;> norm_num [Int.ModEq, Nat.choose]
  · change (7 * j + 2) % 7 = 2 % 7
    omega

example :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 2 2,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 5] :=
  composition_five 0

example :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 2 7,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 5] :=
  composition_five 1

example :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 4 9,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 7] :=
  composition_seven 1

example :
    (∑ a ∈ Finset.Nat.antidiagonalTuple 2 12,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 5] := by
  apply MetaMathlibExt.partition_composition_sum_modEq_zero 5 (by decide) (by norm_num)
    7 (by norm_num [Int.ModEq])
  · intro r hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> norm_num [Int.ModEq]
  · decide

example :
    ¬ (∀ r ≤ (5 - 3) / 2,
      ¬ (3 : ℤ) ≡ (-1 : ℤ) ^ r * ((5 - 3).choose r : ℤ) [ZMOD 5]) := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num [Int.ModEq] at h1

example : (10 : ℤ) ≡ 0 [ZMOD 5] := by norm_num [Int.ModEq]

example :
    ¬ (∑ a ∈ Finset.Nat.antidiagonalTuple 2 1,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 5] := by
  have ha : Finset.Nat.antidiagonalTuple 2 1 = {![(0 : ℕ), 1], ![1, 0]} := by decide
  rw [ha]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
    Finset.mem_singleton, Matrix.vecCons_inj, zero_ne_one, one_ne_zero, and_true,
    and_self, not_false_eq_true, Finset.sum_insert, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fintype.card_unique, Nat.cast_one,
    mul_one, Finset.sum_singleton]
  change ¬ ((Fintype.card (Nat.Partition 0) : ℤ) + Fintype.card (Nat.Partition 1)) % 5 = 0
  rw [Fintype.card_unique, Fintype.card_unique]
  norm_num

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionPartitionCompositionSumModEqZero
