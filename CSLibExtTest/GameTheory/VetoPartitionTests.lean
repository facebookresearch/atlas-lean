/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.VetoPartition

/-!
# Veto counts and PARTITION regressions

Concrete checks of the veto count, of the strict comparison of veto counts (a tie for first is
not a success), of the weight split on explicit ballots, and of the PARTITION gadget on empty,
all-zero, repeated-entry and odd-total instances. PARTITION feasibility of a concrete list is
decided through `List.sublists`. `exists_ballots_partitionToVeto_iff` composes the library
theorems into the count form of the reduction.
-/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.Partition Cslib.GameTheory.VetoPartition

namespace VetoPartitionTests

/-- PARTITION feasibility of a concrete list, through its finite list of sublists. -/
theorem partitionFeasible_iff_sublists (ks : List ℕ) :
    PartitionFeasible ks ↔ ∃ s ∈ ks.sublists, s.sum * 2 = ks.sum :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, List.mem_sublists.mpr hs, h⟩,
    fun ⟨s, hs, h⟩ => ⟨s, List.mem_sublists.mp hs, h⟩⟩

/-- The count form of the reduction: on `partitionToVeto ks`, linear manipulator ballots after
which strictly less weight vetoes `0` than `1` and `2` exist exactly when `ks` has a partition. -/
theorem exists_ballots_partitionToVeto_iff (ks : List ℕ) :
    (∃ T : List (List ℕ), T.length = (partitionToVeto ks).2.1.length ∧
        (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ ∀ c < 3, c ≠ 0 →
          vetoCount ((partitionToVeto ks).1 ++ T.zip (partitionToVeto ks).2.1) 0 <
            vetoCount ((partitionToVeto ks).1 ++ T.zip (partitionToVeto ks).2.1) c) ↔
      PartitionFeasible ks := by
  rw [exists_ballots_iff_sublist _ _ (by decide : (0 : ℕ) < 3), lowOpponent_zero,
    highOpponent_zero, vetoCount_partitionToVeto_zero, vetoCount_partitionToVeto_one,
    vetoCount_partitionToVeto_two, partitionToVeto_weights]
  exact partitionToVeto_sublist_iff ks

/-! ## The veto count -/

example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 2 = 8 := by decide
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 1 = 4 := by decide
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4), ([1, 0, 2], 5)] 0 = 0 := by decide
-- A candidate outside `0, 1, 2` is never vetoed by a linear ballot.
example : vetoCount [([0, 1, 2], 3), ([2, 0, 1], 4)] 3 = 0 := by decide

example : vetoBallot 0 = [1, 2, 0] := by decide
example : vetoBallot 1 = [0, 2, 1] := by decide
example : vetoBallot 2 = [0, 1, 2] := by decide

example : [0, 1, 2].map lowOpponent = [1, 0, 0] := by decide
example : [0, 1, 2].map highOpponent = [2, 2, 1] := by decide

/-! ## Strict comparison of veto counts -/

-- `0` is vetoed with weight 1, `1` and `2` with weight 2: strictly the least.
example : ∀ c < 3, c ≠ 0 → vetoCount [([1, 2, 0], 1), ([0, 2, 1], 2), ([0, 1, 2], 2)] 0 <
    vetoCount [([1, 2, 0], 1), ([0, 2, 1], 2), ([0, 1, 2], 2)] c := by decide
-- A tie between `0` and `2` is not strict.
example : ¬ ∀ c < 3, c ≠ 0 → vetoCount [([1, 2, 0], 2), ([0, 2, 1], 3), ([0, 1, 2], 2)] 0 <
    vetoCount [([1, 2, 0], 2), ([0, 2, 1], 3), ([0, 1, 2], 2)] c := by decide

/-! ## Explicit ballots -/

/-- `[1, 1]`: the two weight-2 manipulators split, one vetoing `1` and one vetoing `2`. -/
example : ∀ c < 3, c ≠ 0 →
    vetoCount ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 2].zip [2, 2]) 0 <
      vetoCount ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 2].zip [2, 2]) c := by
  decide

/-- `[1, 1]`: if both manipulators veto `1`, the veto counts of `0, 1, 2` are `2, 5, 1`, so the
count of `0` is not the least. -/
example : [0, 1, 2].map (vetoCount
    ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 1].zip [2, 2])) = [2, 5, 1] := by
  decide

example : ¬ ∀ c < 3, c ≠ 0 →
    vetoCount ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 1].zip [2, 2]) 0 <
      vetoCount ((partitionToVeto [1, 1]).1 ++ [vetoBallot 1, vetoBallot 1].zip [2, 2]) c := by
  decide

/-- `[]`: no manipulators, and the honest counts `0, 1, 1` already put `0` strictly least. -/
example : ∀ c < 3, c ≠ 0 →
    vetoCount (partitionToVeto []).1 0 < vetoCount (partitionToVeto []).1 c := by decide

/-- `[0, 0]`: zero-weight manipulators change nothing, even when they veto `0`. -/
example : ∀ c < 3, c ≠ 0 →
    vetoCount ((partitionToVeto [0, 0]).1 ++ [vetoBallot 0, vetoBallot 0].zip [0, 0]) 0 <
      vetoCount ((partitionToVeto [0, 0]).1 ++ [vetoBallot 0, vetoBallot 0].zip [0, 0]) c := by
  decide

/-! ## The PARTITION gadget on concrete instances -/

/-- Repeated entries are distinct occurrences: `[2, 1, 1]` splits as `[2] | [1, 1]`. -/
example : PartitionFeasible [2, 1, 1] :=
  (partitionFeasible_iff_sublists _).mpr (by decide)

example : ∃ T : List (List ℕ), T.length = (partitionToVeto [2, 1, 1]).2.1.length ∧
    (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ ∀ c < 3, c ≠ 0 →
      vetoCount ((partitionToVeto [2, 1, 1]).1 ++ T.zip (partitionToVeto [2, 1, 1]).2.1) 0 <
        vetoCount ((partitionToVeto [2, 1, 1]).1 ++ T.zip (partitionToVeto [2, 1, 1]).2.1) c :=
  (exists_ballots_partitionToVeto_iff _).mpr ((partitionFeasible_iff_sublists _).mpr (by decide))

/-- Zero entries: `[0, 3, 0, 3]` splits as `[0, 3] | [0, 3]`. -/
example : PartitionFeasible [0, 3, 0, 3] :=
  (partitionFeasible_iff_sublists _).mpr (by decide)

/-- `[1]` has an odd total: the gadget's weight-split condition fails. -/
example : ¬ ∃ s : List ℕ, s.Sublist ([1].map (2 * ·)) ∧ [1].sum < 1 + s.sum ∧
    [1].sum < 1 + (([1].map (2 * ·)).sum - s.sum) := by
  rw [partitionToVeto_sublist_iff, partitionFeasible_iff_sublists]
  decide

/-- `[3, 1]` has an even total but no half: no manipulation works. -/
example : ¬ ∃ T : List (List ℕ), T.length = (partitionToVeto [3, 1]).2.1.length ∧
    (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ ∀ c < 3, c ≠ 0 →
      vetoCount ((partitionToVeto [3, 1]).1 ++ T.zip (partitionToVeto [3, 1]).2.1) 0 <
        vetoCount ((partitionToVeto [3, 1]).1 ++ T.zip (partitionToVeto [3, 1]).2.1) c := by
  rw [exists_ballots_partitionToVeto_iff, partitionFeasible_iff_sublists]
  decide

/-- `[2, 0]`: a zero entry does not help split an unsplittable total. -/
example : ¬ PartitionFeasible [2, 0] := by
  rw [partitionFeasible_iff_sublists]
  decide

/-! ## Weight split and normalization on a general instance -/

/-- With no honest ballots, a single manipulator of weight `0` leaves a three-way tie. -/
example : ¬ ∃ s : List ℕ, s.Sublist [0] ∧ vetoCount [] 0 < vetoCount [] (lowOpponent 0) + s.sum ∧
    vetoCount [] 0 < vetoCount [] (highOpponent 0) + ([0].sum - s.sum) := by
  rintro ⟨s, hs, h1, -⟩
  have := hs.sum_le_sum fun _ _ => Nat.zero_le _
  simp only [vetoCount_nil, zero_add, List.sum_cons, List.sum_nil, add_zero] at h1 this
  omega

/-- Target `1`, honest weight `5` vetoing `2`, one manipulator of weight `3`: vetoing `0` (the
low opponent) puts `1` strictly least. -/
example : ∃ s : List ℕ, s.Sublist [3] ∧
    vetoCount [([0, 1, 2], 5)] 1 < vetoCount [([0, 1, 2], 5)] (lowOpponent 1) + s.sum ∧
    vetoCount [([0, 1, 2], 5)] 1 <
      vetoCount [([0, 1, 2], 5)] (highOpponent 1) + ([3].sum - s.sum) :=
  ⟨[3], List.Sublist.refl _, by decide, by decide⟩

/-- A ballot list in which a manipulator vetoes the target can be replaced by one in which no
manipulator does. -/
example : ∃ T : List (List ℕ), T.length = 2 ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    (∀ v ∈ T, v.getLast? ≠ some 0) ∧ ∀ c < 3, c ≠ 0 →
      vetoCount ([([0, 1, 2], 4), ([0, 2, 1], 4)] ++ T.zip [1, 2]) 0 <
        vetoCount ([([0, 1, 2], 4), ([0, 2, 1], 4)] ++ T.zip [1, 2]) c := by
  have h : ∃ T : List (List ℕ), T.length = [1, 2].length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
      ∀ c < 3, c ≠ 0 → vetoCount ([([0, 1, 2], 4), ([0, 2, 1], 4)] ++ T.zip [1, 2]) 0 <
        vetoCount ([([0, 1, 2], 4), ([0, 2, 1], 4)] ++ T.zip [1, 2]) c :=
    ⟨[vetoBallot 0, vetoBallot 1], rfl, by decide, by decide⟩
  rw [exists_ballots_iff_sublist _ _ (by decide),
    ← exists_normalized_ballots_iff_sublist _ _ (by decide)] at h
  exact h

example : partitionToVeto [1, 2] =
    ([([1, 2, 0], 3), ([0, 2, 1], 1), ([0, 1, 2], 1)], [2, 4], 0) := by
  decide

/-- Every honest ballot of the reduction is linear, and the target is a candidate. -/
example (ks : List ℕ) : ∀ b ∈ (partitionToVeto ks).1, b.1.Perm [0, 1, 2] :=
  (partitionToVeto_wellFormed ks).1

end VetoPartitionTests
