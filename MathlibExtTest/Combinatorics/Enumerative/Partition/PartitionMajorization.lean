/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.List.GetD

namespace MetaMathlibExt

open YoungDiagram

private def wide : Nat.Partition 4 := ⟨{3, 1}, by decide, by decide⟩
private def square : Nat.Partition 4 := ⟨{2, 2}, by decide, by decide⟩

private theorem wide_rows : wide.parts.sort (· ≥ ·) = [3, 1] := by
  change (↑([3, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ (by decide)]

private theorem square_rows : square.parts.sort (· ≥ ·) = [2, 2] := by
  change (↑([2, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ (by decide)]

private theorem wide_columns : (conjugateParts wide.parts).sort (· ≥ ·) = [2, 1, 1] := by
  change (conjugateParts {3, 1}).sort (· ≥ ·) = _
  rw [conjugateParts_three_one]
  change (↑([2, 1, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ (by decide)]

private theorem square_columns : (conjugateParts square.parts).sort (· ≥ ·) = [2, 2] := by
  have hmem (i j : ℕ) : (i, j) ∈ ofPartition square ↔ i < 2 ∧ j < 2 := by
    simp only [ofPartition, mem_ofRowLens]
    have hlen : (square.parts.sort (· ≥ ·)).length = 2 := by simp [square_rows]
    have hget (k : ℕ) (hk : k < (square.parts.sort (· ≥ ·)).length) :
        (square.parts.sort (· ≥ ·))[k] = 2 := by
      have h : k = 0 ∨ k = 1 := by omega
      have heq : (square.parts.sort (· ≥ ·)).getD k 0 = 2 := by
        rw [square_rows]
        rcases h with rfl | rfl <;> decide
      rw [List.getD_eq_getElem _ _ hk] at heq
      exact heq
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨by omega, by simpa only [hget i hi] using hj⟩
    · rintro ⟨hi, hj⟩
      have hi' : i < (square.parts.sort (· ≥ ·)).length := by omega
      exact ⟨hi', by simpa only [hget i hi'] using hj⟩
  have hsymm : (ofPartition square).transpose = ofPartition square := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_transpose, Prod.swap_prod_mk, hmem, and_comm]
  rw [sort_conjugateParts_eq_rowLens_transpose, hsymm, rowLens_ofPartition_eq_sort_parts,
    square_rows]

-- The original prefixes are (0,3,4,4,…) and (0,2,4,4,…). The conjugate prefixes are
-- (0,2,3,4,…) and (0,2,4,4,…), so the order reverses, including beyond the shorter list.
example : PartitionMajorizes (wide.parts.sort (· ≥ ·)) (square.parts.sort (· ≥ ·)) ∧
    PartitionMajorizes ((conjugateParts square.parts).sort (· ≥ ·))
      ((conjugateParts wide.parts).sort (· ≥ ·)) := by
  rw [wide_rows, square_rows, wide_columns, square_columns]
  constructor
  · apply (partitionMajorizes_iff_sum_take_le (a := [3, 1]) (b := [2, 2]) rfl).2
    intro k
    rcases k with _ | _ | k
    · decide
    · decide
    · rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
      decide
  · apply (partitionMajorizes_iff_sum_take_le (a := [2, 2]) (b := [2, 1, 1]) rfl).2
    intro k
    by_cases h : 3 ≤ k
    · rw [List.take_of_length_le (by simpa using h), List.take_of_length_le (by simp; omega)]
      decide
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl <;> decide

-- The converse order fails on the first row and on the second column, respectively.
example : ¬ PartitionMajorizes (square.parts.sort (· ≥ ·)) (wide.parts.sort (· ≥ ·)) ∧
    ¬ PartitionMajorizes ((conjugateParts wide.parts).sort (· ≥ ·))
      ((conjugateParts square.parts).sort (· ≥ ·)) := by
  rw [wide_rows, square_rows, wide_columns, square_columns]
  constructor
  · intro h
    have hh := (partitionMajorizes_iff_sum_take_le (a := [2, 2]) (b := [3, 1]) rfl).1 h 1
    exact (by decide : ¬ (3 ≤ 2)) hh
  · intro h
    have hh := (partitionMajorizes_iff_sum_take_le (a := [2, 1, 1]) (b := [2, 2]) rfl).1 h 2
    exact (by decide : ¬ (4 ≤ 3)) hh

example : PartitionMajorizes ((conjugateParts square.parts).sort (· ≥ ·))
    ((conjugateParts wide.parts).sort (· ≥ ·)) := by
  apply (partitionMajorizes_iff_conjugate wide square).mp
  rw [wide_rows, square_rows]
  exact partitionMajorizes_three_one_two_two

end MetaMathlibExt
