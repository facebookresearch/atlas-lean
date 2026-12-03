/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.EquivalentDeletions

/-! # Tests for the contiguity of equivalent deletions -/

open List MetaMathlibExt

/-- The example of the source: in `CCCATGATCCC`, deleting `ATG` at position `3` and deleting
`GAT` at position `5` both leave `CCCATCCC`. -/
example : "CCCATGATCCC".toList.take 3 ++ "CCCATGATCCC".toList.drop (3 + 3) =
      "CCCATCCC".toList ∧
    "CCCATGATCCC".toList.take 5 ++ "CCCATGATCCC".toList.drop (5 + 3) = "CCCATCCC".toList := by
  decide

/-- Overlapping deletions (`3 < 5 < 3 + 3`): the deletion of `TGA` at position `4`, between the
two of the source's example, is equivalent to both. -/
example : "CCCATGATCCC".toList.take 4 ++ "CCCATGATCCC".toList.drop (4 + 3) =
      "CCCATGATCCC".toList.take 3 ++ "CCCATGATCCC".toList.drop (3 + 3) ∧
    "CCCATGATCCC".toList.take 4 ++ "CCCATGATCCC".toList.drop (4 + 3) =
      "CCCATGATCCC".toList.take 5 ++ "CCCATGATCCC".toList.drop (5 + 3) :=
  (contiguity_of_equivalent_deletions "CCCATGATCCC".toList 3).2.1 3 5 (by decide) (by decide)
    (by decide) (by decide) 4 (by decide) (by decide)

/-- Distant deletions (`0 + 2 ≤ 2`): in `ACACAC`, the deletions of `AC` at `0` and at `2` leave
the same word, so the deletion of `CA` at `1` is equivalent to both. -/
example : "ACACAC".toList.take 1 ++ "ACACAC".toList.drop (1 + 2) =
      "ACACAC".toList.take 0 ++ "ACACAC".toList.drop (0 + 2) ∧
    "ACACAC".toList.take 1 ++ "ACACAC".toList.drop (1 + 2) =
      "ACACAC".toList.take 2 ++ "ACACAC".toList.drop (2 + 2) :=
  (contiguity_of_equivalent_deletions "ACACAC".toList 2).2.2.1 0 2 (by decide) (by decide)
    (by decide) 1 (by decide) (by decide)

/-- Neighbours: in `CCCATGATCCC` the deletions of length `3` at `5` and `6` are not equivalent,
since `r[5] = 'G'` differs from `r[8] = 'C'`. -/
example : "CCCATGATCCC".toList.take 5 ++ "CCCATGATCCC".toList.drop (5 + 3) ≠
    "CCCATGATCCC".toList.take (5 + 1) ++ "CCCATGATCCC".toList.drop (5 + 1 + 3) := by
  rw [Ne, (contiguity_of_equivalent_deletions "CCCATGATCCC".toList 3).1 5 (by decide)]
  decide

/-- The characterization by periodicity: the deletions of length `3` at `3` and `5` are
equivalent because `r[3] = r[6]` and `r[4] = r[7]`. -/
example : "CCCATGATCCC".toList.take 3 ++ "CCCATGATCCC".toList.drop (3 + 3) =
    "CCCATGATCCC".toList.take 5 ++ "CCCATGATCCC".toList.drop (5 + 3) := by
  rw [(contiguity_of_equivalent_deletions "CCCATGATCCC".toList 3).2.2.2.1 3 5 (by decide)
    (by decide)]
  intro k h₃ h₅
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  all_goals rfl

/-- The class of the deletion of `ATG` at `3` in `CCCATGATCCC` is the run of start positions
`3, 4, 5`: the theorem gives an interval `[a, b]` around `3`, which reaches `5` because the
deletion of `GAT` at `5` also leaves `CCCATCCC`, while the deletions at `2` and `6`, which leave
`CCGATCCC` and `CCCATGCC`, lie outside it. -/
example : ∀ k, k + 3 ≤ "CCCATGATCCC".toList.length →
    ("CCCATGATCCC".toList.take k ++ "CCCATGATCCC".toList.drop (k + 3) =
      "CCCATGATCCC".toList.take 3 ++ "CCCATGATCCC".toList.drop (3 + 3) ↔ 3 ≤ k ∧ k ≤ 5) := by
  obtain ⟨a, b, -, ha, hb, hclass, -⟩ :=
    (contiguity_of_equivalent_deletions "CCCATGATCCC".toList 3).2.2.2.2.1 3 (by decide)
  have h₅ : a ≤ 5 ∧ 5 ≤ b := (hclass 5 (by decide)).1 (by decide)
  have h₂ : ¬(a ≤ 2 ∧ 2 ≤ b) := by
    rw [← hclass 2 (by decide)]
    decide
  have h₆ : ¬(a ≤ 6 ∧ 6 ≤ b) := by
    rw [← hclass 6 (by decide)]
    decide
  obtain rfl : a = 3 := by omega
  obtain rfl : b = 5 := by omega
  exact hclass

/-- Rotation of the deleted alleles: `GAT`, deleted at `5`, is a rotation of `ATG`, deleted at
`3`. -/
example : (fun t : Fin 3 => "CCCATGATCCC".toList[5 + (t : ℕ)]'(by simp; omega)) ∈
    tupleRotationOrbit fun t : Fin 3 => "CCCATGATCCC".toList[3 + (t : ℕ)]'(by simp; omega) :=
  (contiguity_of_equivalent_deletions "CCCATGATCCC".toList 3).2.2.2.2.2.1 3 5 (by decide)
    (by decide) (by decide)

/-- Insertions: inserting `GAT` into `CCCATCCC` after its first `5` letters gives `CCCATGATCCC`,
which the exchange of roles reduces to the deletion of the block `GAT` at `5` from `CCCATGATCCC`,
leaving `CCCATCCC`. -/
example : "CCCATCCC".toList.take 5 ++ "GAT".toList ++ "CCCATCCC".toList.drop 5 =
    "CCCATGATCCC".toList := by
  rw [(contiguity_of_equivalent_deletions "CCCATCCC".toList 3).2.2.2.2.2.2 5 "GAT".toList
    "CCCATGATCCC".toList (by decide) (by decide)]
  decide
