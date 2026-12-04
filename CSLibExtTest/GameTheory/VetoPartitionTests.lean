/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.VetoPartition

/-!
# Veto manipulation and PARTITION regressions

Concrete checks of the veto count, of the strict reading of winning (a tie for first is not a
success), and of the PARTITION reduction on empty, all-zero, repeated-entry and odd-total
instances. PARTITION feasibility of a concrete list is decided through `List.sublists`.
-/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.Partition Cslib.GameTheory.VetoPartition

namespace VetoPartitionTests

/-- PARTITION feasibility of a concrete list, through its finite list of sublists. -/
theorem partitionFeasible_iff_sublists (ks : List ℕ) :
    PartitionFeasible ks ↔ ∃ s ∈ ks.sublists, s.sum * 2 = ks.sum := by
  simp [PartitionFeasible, List.mem_sublists]

/-! ## The veto count -/

example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 2 = 8 := by decide
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 1 = 4 := by decide
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 0 = 0 := by decide
-- A candidate outside `0, 1, 2` is never vetoed by a linear ballot.
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4)] 3 = 0 := by decide

example : vetoBallot 0 = [1, 2, 0] := by decide
example : vetoBallot 1 = [0, 2, 1] := by decide
example : vetoBallot 2 = [0, 1, 2] := by decide

/-! ## Strict winning -/

-- `0` is vetoed with weight 1, `1` and `2` with weight 2: `0` wins.
example : UniqueVetoWinner [([1, 2, 0], 1), ([0, 2, 1], 2), ([0, 1, 2], 2)] 0 := by decide
-- A tie between `0` and `2` is not a win for `0`.
example : ¬ UniqueVetoWinner [([1, 2, 0], 2), ([0, 2, 1], 3), ([0, 1, 2], 2)] 0 := by decide

/-! ## Explicit manipulations -/

/-- `[1, 1]`: the two weight-2 manipulators split, one vetoing `1` and one vetoing `2`. -/
example : VetoManipulable (partitionToVeto [1, 1]).1 (partitionToVeto [1, 1]).2.1
    (partitionToVeto [1, 1]).2.2 :=
  ⟨[vetoBallot 1, vetoBallot 2], rfl, by decide, by decide⟩

/-- `[1, 1]`: if both manipulators veto `1`, the veto totals of `0, 1, 2` are `2, 5, 1`, so `0`
loses to `2`. -/
example : ¬ UniqueVetoWinner
    ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 1].zip (partitionToVeto [1, 1]).2.1)
    0 := by decide

example : [0, 1, 2].map (vetoCount
    ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 1].zip (partitionToVeto [1, 1]).2.1)) =
    [2, 5, 1] := by decide

/-- `[]`: no manipulators, and the honest ballots already make `0` the unique winner. -/
example : VetoManipulable (partitionToVeto []).1 (partitionToVeto []).2.1
    (partitionToVeto []).2.2 :=
  ⟨[], rfl, by decide, by decide⟩

/-- `[0, 0]`: zero-weight manipulators change nothing, even when they veto `0`. -/
example : VetoManipulable (partitionToVeto [0, 0]).1 (partitionToVeto [0, 0]).2.1
    (partitionToVeto [0, 0]).2.2 :=
  ⟨[vetoBallot 0, vetoBallot 0], rfl, by decide, by decide⟩

/-! ## The reduction on concrete instances -/

/-- Repeated entries are distinct occurrences: `[2, 1, 1]` splits as `[2] | [1, 1]`. -/
example : VetoManipulable (partitionToVeto [2, 1, 1]).1 (partitionToVeto [2, 1, 1]).2.1
    (partitionToVeto [2, 1, 1]).2.2 :=
  (partitionToVeto_iff _).mpr ((partitionFeasible_iff_sublists _).mpr (by decide))

/-- Zero entries: `[0, 3, 0, 3]` splits as `[0, 3] | [0, 3]`. -/
example : VetoManipulable (partitionToVeto [0, 3, 0, 3]).1 (partitionToVeto [0, 3, 0, 3]).2.1
    (partitionToVeto [0, 3, 0, 3]).2.2 :=
  (partitionToVeto_iff _).mpr ((partitionFeasible_iff_sublists _).mpr (by decide))

/-- `[1]` has an odd total: no manipulation works. -/
example : ¬ VetoManipulable (partitionToVeto [1]).1 (partitionToVeto [1]).2.1
    (partitionToVeto [1]).2.2 := by
  rw [partitionToVeto_iff, partitionFeasible_iff_sublists]
  decide

/-- `[3, 1]` has an even total but no half: no manipulation works. -/
example : ¬ VetoManipulable (partitionToVeto [3, 1]).1 (partitionToVeto [3, 1]).2.1
    (partitionToVeto [3, 1]).2.2 := by
  rw [partitionToVeto_iff, partitionFeasible_iff_sublists]
  decide

/-- `[2, 0]`: a zero entry does not help split an unsplittable total. -/
example : ¬ VetoManipulable (partitionToVeto [2, 0]).1 (partitionToVeto [2, 0]).2.1
    (partitionToVeto [2, 0]).2.2 := by
  rw [partitionToVeto_iff, partitionFeasible_iff_sublists]
  decide

/-! ## Honest totals and normalization on a general instance -/

/-- With no honest ballots, a single manipulator of weight `0` leaves a three-way tie. -/
example : ¬ VetoManipulable [] [0] 0 := by
  rw [vetoManipulable_iff_sublist]
  rintro ⟨-, s, hs, h1, -⟩
  have := hs.sum_le_sum fun _ _ => Nat.zero_le _
  simp only [vetoCount_nil, zero_add, List.sum_cons, List.sum_nil, add_zero] at h1 this
  omega

example : VetoManipulable [([0, 1, 2], 5)] [3] 0 := by
  rw [vetoManipulable_iff_sublist]
  exact ⟨by decide, [3], List.Sublist.refl _, by decide, by decide⟩

/-- A manipulation in which a manipulator vetoes the target can be replaced by one in which no
manipulator does. -/
example : ∃ T : List (List ℕ), T.length = 2 ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    (∀ v ∈ T, v.getLast? ≠ some 0) ∧
    UniqueVetoWinner ([([0, 1, 2], 4), ([0, 2, 1], 4)] ++ T.zip [1, 2]) 0 := by
  have h : VetoManipulable [([0, 1, 2], 4), ([0, 2, 1], 4)] [1, 2] 0 :=
    ⟨[vetoBallot 0, vetoBallot 1], rfl, by decide, by decide⟩
  obtain ⟨T, hl, hT, hn, hw⟩ := (vetoManipulable_iff_normalized _ _ _).mp h
  exact ⟨T, hl, hT, hn, hw⟩

/-- A target outside `0, 1, 2` is never the unique winner, even when every real candidate is
vetoed and the target is not. -/
example : ¬ UniqueVetoWinner [([0, 1, 2], 1), ([0, 2, 1], 1), ([1, 2, 0], 1)] 3 := by decide

/-- A target outside `0, 1, 2` is never manipulable. -/
example : ¬ VetoManipulable [([0, 1, 2], 1), ([0, 2, 1], 1), ([1, 2, 0], 1)] [] 3 := by
  rintro ⟨T, -, -, hp, -⟩
  exact absurd hp (by decide)

/-- Every honest ballot of the reduction is linear. -/
example (ks : List ℕ) : ∀ b ∈ (partitionToVeto ks).1, b.1.Perm [0, 1, 2] :=
  (partitionToVeto_wellFormed ks).1

end VetoPartitionTests
