/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Data.Finset.NatAntidiagonal

namespace MetaMathlibExt

private def twoTwo : Nat.Partition 4 := ⟨{2, 2}, by decide +kernel, by decide⟩

private theorem twoTwo_sort : twoTwo.parts.sort (· ≥ ·) = [2, 2] := by
  change (([2, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by decide)

-- The 2-by-2 square has three nonempty diagonals of lengths 1, 2, 1.
example : diagonalSequence twoTwo.parts 1 = 1 ∧ diagonalSequence twoTwo.parts 2 = 2 ∧
    diagonalSequence twoTwo.parts 3 = 1 ∧ diagonalSequence twoTwo.parts 4 = 0 := by
  have hdiagram : YoungDiagram.ofPartition twoTwo =
      YoungDiagram.ofRowLens [2, 2] (List.sortedGE_iff_pairwise.mpr (by decide)) := by
    unfold YoungDiagram.ofPartition
    congr 1
    exact twoTwo_sort
  rw [diagonalSequence_succ_eq_card twoTwo 0, diagonalSequence_succ_eq_card twoTwo 1,
    diagonalSequence_succ_eq_card twoTwo 2, diagonalSequence_succ_eq_card twoTwo 3, hdiagram]
  decide +kernel

-- Its only two parts are equal, and its only gap is from the last part to the padded zero.
example : twoTwo.parts.card = 2 ∧
    (twoTwo.parts.sort (· ≥ ·)).getD 0 0 = (twoTwo.parts.sort (· ≥ ·)).getD 1 0 ∧
    (twoTwo.parts.sort (· ≥ ·)).getD 2 0 + 1 < (twoTwo.parts.sort (· ≥ ·)).getD 1 0 := by
  rw [twoTwo_sort]
  decide +kernel

private abbrev multiplicities (k : ℕ) : ℕ := [0, 1, 1, 0, 2].getD k 0

private def minimal : Nat.Partition 21 :=
  ⟨{4, 4, 4, 3, 2, 2, 1, 1}, by decide +kernel, by decide⟩

private def maximal : Nat.Partition 21 := ⟨{8, 6, 4, 3}, by decide +kernel, by decide⟩

-- The minimal partition of Figure 3 is not the maximal one, so it has a repeated part.
example : ∃ i, i + 1 < minimal.parts.card ∧
    (minimal.parts.sort (· ≥ ·)).getD i 0 = (minimal.parts.sort (· ≥ ·)).getD (i + 1) 0 := by
  have hparts : (↑(diagonalMinPartition 4 multiplicities) : Multiset ℕ) = minimal.parts := by
    rw [diagonalMinPartition_four_example]
    rfl
  have hd : diagonalSequence minimal.parts = diagonalOfList (diagonalNormalForm 4 multiplicities) :=
    hparts ▸ (diagonalSequence_max_eq_min_and_multiset 4 multiplicities).2.1
  apply (exists_eq_succ_of_ne_diagonalMaxPartition minimal 4 multiplicities hd).1
  rw [diagonalMaxPartition_four_example]
  intro he
  have hlen := congrArg List.length he
  rw [Multiset.length_sort] at hlen
  exact (by decide : minimal.parts.card ≠ 4) hlen

-- The maximal partition of Figure 3 is not the minimal one, so it has a large gap.
example : ∃ i, i < maximal.parts.card ∧
    (maximal.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1 < (maximal.parts.sort (· ≥ ·)).getD i 0 := by
  have hparts : (↑(diagonalMaxPartition 4 multiplicities) : Multiset ℕ) = maximal.parts := by
    rw [diagonalMaxPartition_four_example]
    rfl
  obtain ⟨hmax, hmin, _⟩ := diagonalSequence_max_eq_min_and_multiset 4 multiplicities
  have hd : diagonalSequence maximal.parts = diagonalOfList (diagonalNormalForm 4 multiplicities) :=
    hparts ▸ hmax.trans hmin
  apply (exists_eq_succ_of_ne_diagonalMaxPartition maximal 4 multiplicities hd).2
  rw [diagonalMinPartition_four_example]
  intro he
  have hlen := congrArg List.length he
  rw [Multiset.length_sort] at hlen
  exact (by decide : maximal.parts.card ≠ 8) hlen

end MetaMathlibExt
