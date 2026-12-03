/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Tactic.IntervalCases

/-! # Majorization in a diagonal class, including the empty class -/

open Finset MetaMathlibExt

private abbrev middleParts : Multiset ℕ := ↑([3, 3] : List ℕ)
private abbrev middlePartition := Nat.Partition.ofMultiset middleParts

private theorem middle_diagonal : diagonalSequence middlePartition.parts =
    diagonalOfList (diagonalNormalForm 2 fun _ => 1) := by
  have parts : middlePartition.parts = middleParts := by decide
  have form : diagonalNormalForm 2 (fun _ => 1) = [1, 2, 2, 1] := by decide
  rw [parts, form]
  have count (t : ℕ) : middleParts.countP (t ≤ ·) = if t ≤ 3 then 2 else 0 := by
    change (3 ::ₘ 3 ::ₘ (0 : Multiset ℕ)).countP (t ≤ ·) = _
    simp only [Multiset.countP_cons, Multiset.countP_zero]
    split <;> rfl
  funext k
  by_cases hk : k < 5
  · interval_cases k <;> decide
  · have leftZero : diagonalSequence middleParts k = 0 := by
      unfold diagonalSequence
      apply Finset.card_eq_zero.mpr
      ext i
      simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨hi, hik⟩, hcount⟩
      rw [count] at hcount
      split at hcount <;> omega
    rw [leftZero]
    obtain ⟨j, hj⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    subst k
    rfl

example : PartitionMajorizes [4, 2] [3, 3] ∧ PartitionMajorizes [3, 3] [2, 2, 1, 1] ∧
    (([2, 2, 1, 1] : List ℕ).take 1).sum < (([3, 3] : List ℕ).take 1).sum ∧
    (([3, 3] : List ℕ).take 1).sum < (([4, 2] : List ℕ).take 1).sum := by
  have hsort : middlePartition.parts.sort (· ≥ ·) = [3, 3] := by
    rw [show middlePartition.parts = middleParts by decide]
    exact List.mergeSort_eq_self _ (by decide : ([3, 3] : List ℕ).Pairwise (· ≥ ·))
  have hmax : diagonalMaxPartition 2 (fun _ => 1) = [4, 2] := by decide
  have hmin : diagonalMinPartition 2 (fun _ => 1) = [2, 2, 1, 1] := by decide
  have h := diagonalMaxPartition_majorizes_majorizes_min middlePartition 2 (fun _ => 1) middle_diagonal
  rw [hsort, hmax, hmin] at h
  exact ⟨h.1, h.2, by decide, by decide⟩

example (s : ℕ → ℕ) : PartitionMajorizes ([] : List ℕ) [] ∧ PartitionMajorizes ([] : List ℕ) [] := by
  let p : Nat.Partition 0 := Nat.Partition.ofMultiset (0 : Multiset ℕ)
  have hp : p.parts = 0 := by decide
  have hdiag : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm 0 s) := by
    rw [hp]
    funext k
    have hz : ((Icc 1 k).filter fun i : ℕ => i ≤ (0 : Multiset ℕ).countP (k + 1 - i ≤ ·)) = ∅ := by
      ext i
      simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨hi, _⟩, hc⟩
      simp at hc
      omega
    change ((Icc 1 k).filter _).card = _
    rw [hz]
    cases k <;> rfl
  have h := diagonalMaxPartition_majorizes_majorizes_min p 0 s hdiag
  simpa [hp, diagonalMaxPartition, diagonalMinPartition] using h
