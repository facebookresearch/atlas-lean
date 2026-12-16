/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastTriangularEqNonnegCrank

/-!
# Tests for the signed triangular sum and nonnegative crank

Concrete multiplicity thresholds give weighted nonnegative crank counts of eight.
The partition `(2, 1)` witnesses crank zero.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 12 (i).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace MercaDistinctPartsSumSumDistinctPartsMultAtLeastTriangularEqNonnegCrank

open MetaMathlibExt

private lemma small_partition_counts :
    Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 ∧ Fintype.card (Nat.Partition 4) = 5 := by
  have h₂ := Nat.Partition.mul_card_eq_sum 2
  norm_num [Finset.sum_Icc_succ_top] at h₂
  have hp₂ : Fintype.card (Nat.Partition 2) = 2 := by omega
  have h₃ := Nat.Partition.mul_card_eq_sum 3
  norm_num [Finset.sum_Icc_succ_top, hp₂] at h₃
  have hp₃ : Fintype.card (Nat.Partition 3) = 3 := by omega
  have h₄ := Nat.Partition.mul_card_eq_sum 4
  norm_num [Finset.sum_Icc_succ_top, hp₂, hp₃] at h₄
  exact ⟨hp₂, hp₃, by omega⟩

example :
    ∑ j ∈ (Finset.range 5).filter (fun j => 1 * j ≤ 4),
      (j : ℤ) * ((Finset.univ.filter fun μ : Nat.Partition (4 - 1 * j) =>
        0 ≤ partitionCrank μ).card : ℤ) = 8 := by
  rw [← sumDistinctPartsMultAtLeast_triangular_eq_nonnegCrank 1 4 (by decide)]
  obtain ⟨hp₂, hp₃, hp₄⟩ := small_partition_counts
  norm_num [Finset.sum_filter, Finset.sum_range_succ,
    sumDistinctPartsMultAtLeast_eq_sum_partition 1 _ (by decide), hp₂, hp₃, hp₄]

example :
    ∑ j ∈ (Finset.range 7).filter (fun j => 2 * j ≤ 6),
      (j : ℤ) * ((Finset.univ.filter fun μ : Nat.Partition (6 - 2 * j) =>
        0 ≤ partitionCrank μ).card : ℤ) = 8 := by
  rw [← sumDistinctPartsMultAtLeast_triangular_eq_nonnegCrank 2 6 (by decide)]
  obtain ⟨hp₂, hp₃, hp₄⟩ := small_partition_counts
  norm_num [Finset.sum_filter, Finset.sum_range_succ,
    sumDistinctPartsMultAtLeast_eq_sum_partition 2 _ (by decide), hp₂, hp₃, hp₄]

example :
    partitionCrank (Nat.Partition.ofSums 3 ({2, 1} : Multiset ℕ) (by decide)) = 0 := by
  norm_num [partitionCrank, Nat.Partition.ofSums]

end MercaDistinctPartsSumSumDistinctPartsMultAtLeastTriangularEqNonnegCrank
end MathlibExtTest.Combinatorics.Enumerative.Partition
