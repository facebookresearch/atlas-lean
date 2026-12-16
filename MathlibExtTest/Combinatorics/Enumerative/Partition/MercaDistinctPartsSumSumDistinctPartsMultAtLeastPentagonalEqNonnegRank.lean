/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqNonnegRank

/-!
# Tests for the pentagonal sum and nonnegative rank

The tests distinguish nonnegative rank from unrestricted partition counts, exercise a
multiplicity threshold greater than one, and retain a nonzero second pentagonal term.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

namespace MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqNonnegRank

open MetaMathlibExt

private lemma nonneg_rank_two :
    (Finset.univ.filter fun μ : Nat.Partition 2 => 0 ≤ dysonRank μ).card = 1 := by
  have hmem (μ : Nat.Partition 2) (h : 0 ≤ dysonRank μ) : 2 ∈ μ.parts := by
    by_contra h2
    have heq : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun x hx => by
        have hxpos := μ.parts_pos hx
        have hxle := μ.le_of_mem_parts hx
        have hxne : x ≠ 2 := by rintro rfl; exact h2 hx
        omega
    have hcard : μ.parts.card = 2 := by
      have hsum := congrArg Multiset.sum heq
      rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum.symm
    have hrank : dysonRank μ = -1 := by
      rw [dysonRank, heq, hcard]
      norm_num
    omega
  have hle : (Finset.univ.filter fun μ : Nat.Partition 2 => 0 ≤ dysonRank μ).card ≤
      (Finset.univ.filter fun μ : Nat.Partition 2 => 2 ∈ μ.parts).card := by
    apply Finset.card_le_card
    intro μ hμ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem μ (Finset.mem_filter.mp hμ).2⟩
  have hcard : (Finset.univ.filter fun μ : Nat.Partition 2 => 2 ∈ μ.parts).card = 1 := by
    rw [← Fintype.card_subtype, Fintype.card_congr
      (Nat.Partition.partitionWithPartEquiv (by decide : 0 < 2) (by decide : 2 ≤ 2))]
    simp
  have hpos : 0 < (Finset.univ.filter fun μ : Nat.Partition 2 => 0 ≤ dysonRank μ).card := by
    apply Finset.card_pos.mpr
    refine ⟨Nat.Partition.indiscrete 2, ?_⟩
    simp [dysonRank]
  omega

example : dysonRank (Nat.Partition.ofSums 2 {1, 1} (by decide)) = -1 := by
  norm_num [dysonRank, Nat.Partition.ofSums, Multiset.filter_cons]
  decide

example : (sumDistinctPartsMultAtLeast 2 4 : ℤ) - sumDistinctPartsMultAtLeast 2 2 = 3 := by
  have h := sumDistinctPartsMultAtLeast_pentagonal_eq_nonnegRank 2 4 (by decide)
  rw [show (Finset.range 5).filter (fun j => j * (3 * j + 1) / 2 ≤ 4) = {0, 1} by decide,
    show (Finset.range 5).filter (fun j => 2 * j ≤ 4) = {0, 1, 2} by decide] at h
  have hzero : (Finset.univ.filter fun μ : Nat.Partition 0 => 0 ≤ dysonRank μ).card = 1 := by
    simp [dysonRank, Nat.Partition.partition_zero_parts]
  rw [Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  norm_num only [] at h
  rw [nonneg_rank_two, hzero] at h
  norm_num at h
  simpa only [sub_eq_add_neg] using h

example : sumDistinctPartsMultAtLeast 2 2 = 1 := by
  have h := sumDistinctPartsMultAtLeast_eq_sum_partition 2 2 (by decide)
  rw [show (Finset.range 3).filter (fun j => 2 * j ≤ 2) = {0, 1} by decide] at h
  simpa using h

example : (sumDistinctPartsMultAtLeast 1 8 : ℤ) - sumDistinctPartsMultAtLeast 1 6 + 1 =
    ∑ j ∈ Finset.range 9, (j : ℤ) *
      ((Finset.univ.filter fun μ : Nat.Partition (8 - 1 * j) => 0 ≤ dysonRank μ).card : ℤ) := by
  have h := sumDistinctPartsMultAtLeast_pentagonal_eq_nonnegRank 1 8 (by decide)
  rw [show (Finset.range 9).filter (fun j => j * (3 * j + 1) / 2 ≤ 8) = {0, 1, 2} by decide,
    show (Finset.range 9).filter (fun j => 1 * j ≤ 8) = Finset.range 9 by decide] at h
  have hone := (sumDistinctParts_small_values 1 0).2.2.2.1
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub,
    Int.reducePow, Int.reduceNeg, one_mul, neg_one_mul, hone, Nat.cast_one] at h
  simpa only [sub_eq_add_neg, add_assoc] using h

end MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqNonnegRank

end MathlibExtTest.Combinatorics.Enumerative.Partition
