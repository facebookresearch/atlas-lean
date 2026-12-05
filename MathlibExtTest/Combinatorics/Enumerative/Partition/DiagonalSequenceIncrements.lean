/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
import Mathlib.Data.List.GetD

namespace MetaMathlibExt

open Finset

private abbrev parts : Multiset ℕ := {7, 7, 4, 1, 1, 1}
private abbrev counts : List ℕ := [0, 1, 2, 3, 4, 4, 4, 2, 1, 0]

-- Count the cells of each diagonal directly from the six rows of Figure 1.
example : ((List.range 10).map fun k => ((range 6).filter fun i =>
    i < k ∧ k - i ≤ ([7, 7, 4, 1, 1, 1] : List ℕ).getD i 0).card) = counts := by
  decide +kernel

private theorem sample_diagonal (k : ℕ) (hk : k < 10) :
    diagonalSequence parts k = counts.getD k 0 := by
  have h := congrArg (fun l : List ℕ => l.getD k 0)
    diagonalSequence_seven_seven_four_one_one_one
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range] at h
  exact h

-- The initial rise is by one and the first four positive diagonals are full.
example : diagonalSequence parts 4 ≤ diagonalSequence parts 3 + 1 ∧
    diagonalSequence parts 4 = diagonalSequence parts 3 + 1 ∧
    ∀ j ∈ Icc 1 4, diagonalSequence parts j = j := by
  rw [sample_diagonal 4 (by decide), sample_diagonal 3 (by decide)]
  refine ⟨by decide, by decide, fun j hj => ?_⟩
  have hj' := mem_Icc.mp hj
  rw [sample_diagonal j (by omega)]
  have hj'' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj'' with rfl | rfl | rfl | rfl <;> decide

-- The plateau starts at 4, and a strict drop from 4 to 2 is followed by another drop.
example : diagonalSequence parts 5 = diagonalSequence parts 4 ∧
    diagonalSequence parts 6 = diagonalSequence parts 5 ∧
    diagonalSequence parts 7 < diagonalSequence parts 6 ∧
    diagonalSequence parts 8 < diagonalSequence parts 7 := by
  rw [sample_diagonal 4 (by decide), sample_diagonal 5 (by decide),
    sample_diagonal 6 (by decide), sample_diagonal 7 (by decide), sample_diagonal 8 (by decide)]
  decide

example : diagonalSequence parts 6 ≤ diagonalSequence parts 5 →
    diagonalSequence parts 7 ≤ diagonalSequence parts 6 := by
  have h := (diagonalSequence_succ_le_and_antitone (Nat.Partition.ofMultiset parts) 5).2
  rwa [show (Nat.Partition.ofMultiset parts).parts = parts by decide] at h

end MetaMathlibExt
