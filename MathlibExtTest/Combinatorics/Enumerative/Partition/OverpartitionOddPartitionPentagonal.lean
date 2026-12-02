/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence

/-! # Tests for the partition convolution for overpartitions into odd parts -/

namespace MetaMathlibExt

private def partitionPentagonalSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
    (-1 : ℤ) ^ ((k + 1) / 2).natAbs
      * (Fintype.card (Nat.Partition (n - (k * (3 * k + 1) / 2).toNat)) : ℤ)

-- The empty overpartition and the empty partition each contribute once.
example : (overpartitionOddPartsCount 0 : ℤ) = 1 ∧ partitionPentagonalSum 0 = 1 := by
  constructor
  · norm_num [overpartitionOddPartsCount_zero]
  · decide

-- At degree five the indices -2, -1, 0, 1 contribute -p(0), p(4), p(5), -p(3).
example : partitionPentagonalSum 5 =
    -(1 : ℤ) + Fintype.card (Nat.Partition 4) + Fintype.card (Nat.Partition 5) -
      Fintype.card (Nat.Partition 3) := by
  unfold partitionPentagonalSum
  rw [show ((Finset.Icc (-((5 : ℕ) : ℤ)) (5 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((5 : ℕ) : ℤ))) = {-2, -1, 0, 1} by decide]
  norm_num [Finset.sum_insert, Fintype.card_unique]
  simp only [sub_eq_add_neg, add_assoc]

-- Compute the odd-part count independently using the square recurrence at 1, 3 and 5.
example : (overpartitionOddPartsCount 5 : ℤ) = 8 := by
  have h1 := overpartitionOdd_square_recurrence 1
  have h3 := overpartitionOdd_square_recurrence 3
  have h5 := overpartitionOdd_square_recurrence 5
  rw [show ((Finset.Icc 1 1).filter fun k : ℕ => 2 * k ^ 2 ≤ 1) = ∅ by decide] at h1
  rw [show ((Finset.Icc 1 3).filter fun k : ℕ => 2 * k ^ 2 ≤ 3) = {1} by decide] at h3
  rw [show ((Finset.Icc 1 5).filter fun k : ℕ => 2 * k ^ 2 ≤ 5) = {1} by decide] at h5
  norm_num [show 3 ∉ (Finset.Icc 1 3).image (fun m : ℕ => m ^ 2) by decide,
    show 5 ∉ (Finset.Icc 1 5).image (fun m : ℕ => m ^ 2) by decide] at h1 h3 h5
  omega

-- The shift at -1 has positive sign, so both partitions of sizes zero and one contribute.
private theorem partitionPentagonalSum_one : partitionPentagonalSum 1 = 2 := by
  unfold partitionPentagonalSum
  rw [show ((Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((1 : ℕ) : ℤ))) = {-1, 0} by decide]
  norm_num [Finset.sum_insert, Fintype.card_unique]

example : (overpartitionOddPartsCount 1 : ℤ) = 2 :=
  (overpartitionOdd_eq_sum_partition_pentagonal 1).trans partitionPentagonalSum_one

end MetaMathlibExt
