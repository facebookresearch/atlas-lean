/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec

namespace MetaMathlibExt

open Finset

private abbrev multiplicities (k : ℕ) : ℕ := [0, 1, 1, 0, 2].getD k 0

-- Compute the required size from the multiplicities, independently of the row sum.
private theorem prescribedSize : 4 * (4 + 1) / 2 + ∑ k ∈ Icc 1 4, k * multiplicities k = 21 := by
  decide +kernel

-- The explicit rows contribute 21 boxes and have gaps 2, 2, 1, 3 (ending at the zero row).
example : ((diagonalMaxPartition 4 multiplicities).sum = 21 ∧
      ∀ x ∈ diagonalMaxPartition 4 multiplicities, 0 < x) ∧
    (diagonalMaxPartition 4 multiplicities).SortedGT ∧
    (∀ i ∈ Ico 1 4, multiplicities i =
      (diagonalMaxPartition 4 multiplicities).getD (i - 1) 0 -
      (diagonalMaxPartition 4 multiplicities).getD i 0 - 1) ∧
    multiplicities 4 = (diagonalMaxPartition 4 multiplicities).getD 3 0 - 1 := by
  rw [diagonalMaxPartition_four_example]
  exact ⟨by decide, by decide, by decide +kernel, by decide⟩

-- Figure 2 gives the diagonal counts in the same four rows. Count occupied cells by row,
-- and compare with the prescribed list using the public example for the normal form.
example : ((List.range 9).map fun k => ((range 4).filter fun j =>
    j < k ∧ k - j ≤ ([8, 6, 4, 3] : List ℕ).getD j 0).card) =
      0 :: diagonalNormalForm 4 multiplicities := by
  rw [diagonalNormalForm_four_example]
  decide +kernel

example : diagonalSequence ↑([8, 6, 4, 3] : List ℕ) =
    diagonalOfList [1, 2, 3, 4, 4, 4, 2, 1] := by
  obtain ⟨hmax, hmin, _⟩ := diagonalSequence_max_eq_min_and_multiset 4 multiplicities
  simpa only [diagonalMaxPartition_four_example, diagonalNormalForm_four_example] using
    hmax.trans hmin

example : diagonalSequence ↑(diagonalMaxPartition 4 multiplicities) =
    diagonalOfList [1, 2, 3, 4, 4, 4, 2, 1] := by
  have h := diagonalMaxPartition_spec 21 4 (by decide) multiplicities prescribedSize
  simpa only [diagonalNormalForm_four_example] using h.2.2.1

end MetaMathlibExt
