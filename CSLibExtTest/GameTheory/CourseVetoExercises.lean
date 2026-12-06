/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExtTest.GameTheory.VetoPartitionTests

/-!
# Course exercises: weighted coalitional manipulation under veto

Checked solutions for exercises 11.2, 12.1 and 12.2 of the social choice and rank aggregation
course, run against `Cslib.GameTheory.VetoPartition`. Candidates are `A = 0`, `B = 1`, `C = 2`;
a ballot is a list ranking them, most preferred first, with a natural weight. `vetoScore` is the
veto score itself (the weight of the ballots that do not rank a candidate last), used to state
the exercises' numbers; `vetoScore_add_vetoCount` relates it to the library's `vetoCount`. A
manipulation succeeds when, after the coalition's linear ballots, strictly less weight vetoes
the target than each other candidate (a tie for first is failure); the library decides this
through the weight split of `exists_ballots_iff_sublist`. `WeakVetoWinner` and
`WeakVetoManipulable` are the co-winner reading, defined here only to show where the answers
differ.

* Exercise 11.2. Sincere `ABC` and `BAC`, weight `1` each; target `C`. Coalition weights
  `[3, 3]`: yes, with `ACB` and `BCA`, scores `5, 5, 6` (`veto_33_yes`). Coalition weights
  `[2, 3]`: no (`veto_23_no`); the best is a tie at `5` (`veto_23_tie`), so the co-winner
  question answers yes (`veto_23_weak_yes`).
* Exercise 12.1. The reduction `partitionToVeto` on `[1, 1, 2]` and `[1, 3]` has the same
  sincere part, with scores `2, 5, 5` (`honest_same`). On `[1, 1, 2]` the coalition of weights
  `2, 2, 4` succeeds with scores `10, 9, 9` (`reduction_112_yes`). On `[1, 3]` the coalition can
  add `0, 2, 6, 8` veto weight to `C`, never the required `4`, so the instance is a no-instance
  (`reduction_13_no`). The sincere `ABC` ballot adds `1`, giving final veto counts `1, 3, 7, 9`.
* Exercise 12.2. On `[1]`, the single coalition member of weight `2` vetoing `B` makes `A` a
  co-winner with scores `4, 2, 4`, although `[1]` has no partition and the strict instance is a
  no-instance (`reduction_weak_reading_wrong`).
-/

set_option autoImplicit false

namespace CourseVetoExercises

open MetaMathlibExt.Complexity.NPComplete.Partition Cslib.GameTheory.VetoPartition

@[expose] public section

/-- The veto score of `c`: the total weight of the ballots that do not rank `c` last. -/
def vetoScore (ballots : List (List ℕ × ℕ)) (c : ℕ) : ℕ :=
  (ballots.map fun b => if b.1.getLast? = some c then 0 else b.2).sum

/-- Veto score and veto count of a candidate add up to the total weight. -/
theorem vetoScore_add_vetoCount (ballots : List (List ℕ × ℕ)) (c : ℕ) :
    vetoScore ballots c + vetoCount ballots c = (ballots.map Prod.snd).sum := by
  induction ballots with
  | nil => rfl
  | cons b bs ih =>
    simp only [vetoScore, vetoCount, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega

/-- `p` is a co-winner among `0, 1, 2`: no candidate is vetoed with strictly less weight. -/
def WeakVetoWinner (ballots : List (List ℕ × ℕ)) (p : ℕ) : Prop :=
  p < 3 ∧ ∀ c < 3, vetoCount ballots p ≤ vetoCount ballots c

instance (ballots : List (List ℕ × ℕ)) (p : ℕ) : Decidable (WeakVetoWinner ballots p) :=
  inferInstanceAs (Decidable (p < 3 ∧ ∀ c < 3, vetoCount ballots p ≤ vetoCount ballots c))

/-- The co-winner reading of manipulation. -/
def WeakVetoManipulable (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) : Prop :=
  ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    WeakVetoWinner (S ++ T.zip ws) p

/-- A finite sublist criterion for strict veto manipulation: some sublist of the coalition
weights must satisfy both strict veto-count inequalities. -/
theorem exists_ballots_iff_sublists (S : List (List ℕ × ℕ)) (ws : List ℕ) {p : ℕ} (hp : p < 3) :
    (∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
        ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c) ↔
      ∃ s ∈ ws.sublists, vetoCount S p < vetoCount S (lowOpponent p) + s.sum ∧
        vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum) := by
  rw [exists_ballots_iff_sublist S ws hp]
  simp only [List.mem_sublists]

/-! ## Exercise 11.2 -/

/-- Sincere `ABC` and `BAC`, weight `1` each. -/
def sincere : List (List ℕ × ℕ) := [([0, 1, 2], 1), ([1, 0, 2], 1)]

/-- The sincere scores are `2, 2, 0`. -/
example : [0, 1, 2].map (vetoScore sincere) = [2, 2, 0] := by decide

/-- **Weights `[3, 3]`: yes.** `ACB` and `BCA` give scores `5, 5, 6`, and `C` wins strictly. -/
theorem veto_33_yes :
    (∀ v ∈ [[0, 2, 1], [1, 2, 0]], v.Perm [0, 1, 2]) ∧
      [0, 1, 2].map (vetoScore (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [3, 3])) = [5, 5, 6] ∧
      ∀ c < 3, c ≠ 2 → vetoCount (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [3, 3]) 2 <
        vetoCount (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [3, 3]) c := by
  decide

/-- **Weights `[2, 3]`: no.** No pair of linear ballots makes `C` the unique veto winner. -/
theorem veto_23_no : ¬ ∃ T : List (List ℕ), T.length = [2, 3].length ∧
    (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    ∀ c < 3, c ≠ 2 →
      vetoCount (sincere ++ T.zip [2, 3]) 2 < vetoCount (sincere ++ T.zip [2, 3]) c := by
  rw [exists_ballots_iff_sublists _ _ (by decide)]
  decide

/-- The best the coalition `[2, 3]` can do is a tie at `5`: `ACB` (weight `2`) and `BCA`
(weight `3`) give scores `4, 5, 5`. -/
theorem veto_23_tie :
    [0, 1, 2].map (vetoScore (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [2, 3])) = [4, 5, 5] ∧
      WeakVetoWinner (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [2, 3]) 2 ∧
      ¬ ∀ c < 3, c ≠ 2 → vetoCount (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [2, 3]) 2 <
        vetoCount (sincere ++ [[0, 2, 1], [1, 2, 0]].zip [2, 3]) c := by
  decide

/-- As a co-winner question, the answer for `[2, 3]` is yes. -/
theorem veto_23_weak_yes : WeakVetoManipulable sincere [2, 3] 2 :=
  ⟨[[0, 2, 1], [1, 2, 0]], rfl, by decide, veto_23_tie.2.1⟩

/-! ## Exercise 12.1 -/

/-- Both inputs total `4` and have the same sincere ballots: `BCA` weight `4`, `ACB` and `ABC`
weight `1`, with scores `2, 5, 5`. -/
theorem honest_same :
    (partitionToVeto [1, 1, 2]).1 = (partitionToVeto [1, 3]).1 ∧
      (partitionToVeto [1, 3]).1 = [([1, 2, 0], 4), ([0, 2, 1], 1), ([0, 1, 2], 1)] ∧
      [0, 1, 2].map (vetoScore (partitionToVeto [1, 3]).1) = [2, 5, 5] := by
  decide

/-- **`[1, 1, 2]`: yes.** The member of weight `4` vetoes `C` and the two of weight `2` veto
`B`, giving scores `10, 9, 9`; this matches the partition `{2}, {1, 1}`. -/
theorem reduction_112_yes :
    (partitionToVeto [1, 1, 2]).2.1 = [2, 2, 4] ∧
      (∀ c < 3, c ≠ 0 → vetoCount ((partitionToVeto [1, 1, 2]).1 ++
          [vetoBallot 1, vetoBallot 1, vetoBallot 2].zip [2, 2, 4]) 0 <
        vetoCount ((partitionToVeto [1, 1, 2]).1 ++
          [vetoBallot 1, vetoBallot 1, vetoBallot 2].zip [2, 2, 4]) c) ∧
      [0, 1, 2].map (vetoScore ((partitionToVeto [1, 1, 2]).1 ++
        [vetoBallot 1, vetoBallot 1, vetoBallot 2].zip [2, 2, 4])) = [10, 9, 9] ∧
      PartitionFeasible [1, 1, 2] :=
  ⟨rfl, by decide, by decide, (VetoPartitionTests.partitionFeasible_iff_sublists _).mpr (by decide)⟩

/-- **`[1, 3]`: no.** The coalition weights are `2, 6`, so its contribution to the veto weight
against `C` can be `0, 2, 6, 8`, never `4`. The image is a no-instance, and `[1, 3]` has no
partition. -/
theorem reduction_13_no :
    (partitionToVeto [1, 3]).2.1 = [2, 6] ∧ [2, 6].sublists.map List.sum = [0, 2, 6, 8] ∧
      (¬ ∃ T : List (List ℕ), T.length = [2, 6].length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
        ∀ c < 3, c ≠ 0 → vetoCount ((partitionToVeto [1, 3]).1 ++ T.zip [2, 6]) 0 <
          vetoCount ((partitionToVeto [1, 3]).1 ++ T.zip [2, 6]) c) ∧
      ¬ PartitionFeasible [1, 3] := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · rw [exists_ballots_iff_sublists _ _ (by decide)]
    decide
  · rw [VetoPartitionTests.partitionFeasible_iff_sublists]
    decide

/-- Including the sincere `ABC` ballot of weight `1`, the possible total weights vetoing `C`
are `1, 3, 7, 9`, not the coalition contributions `0, 2, 6, 8`. -/
example : [2, 6].sublists.map (fun s => vetoCount (partitionToVeto [1, 3]).1 2 + s.sum) =
    [1, 3, 7, 9] := by decide

/-- The sublist criterion rules out a strict win in the veto instance for `[1, 3]`. -/
example : ¬ ∃ T : List (List ℕ), T.length = (partitionToVeto [1, 3]).2.1.length ∧
    (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ ∀ c < 3, c ≠ 0 →
      vetoCount ((partitionToVeto [1, 3]).1 ++ T.zip (partitionToVeto [1, 3]).2.1) 0 <
        vetoCount ((partitionToVeto [1, 3]).1 ++ T.zip (partitionToVeto [1, 3]).2.1) c :=
  fun h => reduction_13_no.2.2.2 ((VetoPartitionTests.exists_ballots_partitionToVeto_iff _).mp h)

/-! ## Exercise 12.2 -/

/-- **The co-winner reading breaks the reduction.** On `[1]` the sincere scores are `2, 2, 2`;
the coalition member of weight `2` vetoing `B` gives `4, 2, 4`, so `A` is a co-winner. Yet `[1]`
has no partition, and the strict instance is a no-instance. -/
theorem reduction_weak_reading_wrong :
    [0, 1, 2].map (vetoScore (partitionToVeto [1]).1) = [2, 2, 2] ∧
      [0, 1, 2].map (vetoScore ((partitionToVeto [1]).1 ++ [vetoBallot 1].zip [2])) =
        [4, 2, 4] ∧
      WeakVetoManipulable (partitionToVeto [1]).1 (partitionToVeto [1]).2.1
        (partitionToVeto [1]).2.2 ∧
      ¬ PartitionFeasible [1] ∧
      ¬ ∃ T : List (List ℕ), T.length = (partitionToVeto [1]).2.1.length ∧
        (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ ∀ c < 3, c ≠ 0 →
          vetoCount ((partitionToVeto [1]).1 ++ T.zip (partitionToVeto [1]).2.1) 0 <
            vetoCount ((partitionToVeto [1]).1 ++ T.zip (partitionToVeto [1]).2.1) c := by
  have hnp : ¬ PartitionFeasible [1] := by
    rw [VetoPartitionTests.partitionFeasible_iff_sublists]
    decide
  exact ⟨by decide, by decide, ⟨[vetoBallot 1], rfl, by decide, by decide⟩, hnp,
    fun h => hnp ((VetoPartitionTests.exists_ballots_partitionToVeto_iff _).mp h)⟩

end

end CourseVetoExercises
