/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.VetoKnapsack

/-!
# Veto manipulation as MULTIPLE KNAPSACK: regressions

Concrete packings of the knapsack instance of a veto manipulation instance, the two filler
items that cannot share or swap knapsacks, a target candidate other than `0`, and the
composition with the PARTITION reduction.
-/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.Complexity.NPComplete.MultipleKnapsack
open Cslib.GameTheory.VetoPartition

namespace VetoKnapsackTests

example : lowOpponent 0 = 1 ∧ highOpponent 0 = 2 := by decide
example : lowOpponent 1 = 0 ∧ highOpponent 1 = 2 := by decide
example : lowOpponent 2 = 0 ∧ highOpponent 2 = 1 := by decide

/-- The instance of `partitionToVeto [1, 1]`: `W = 4`, honest vetoes `2, 1, 1`, so `M = 7`;
items `(2, 1), (2, 1)` and fillers `(10, 1)`, `(17, 1)`; capacities `12` and `19`. -/
example : vetoKnapsack (partitionToVeto [1, 1]).1 (partitionToVeto [1, 1]).2.1 0 4 =
    ([(2, 1), (2, 1), (10, 1), (17, 1)], [12, 19], 4) := by decide

/-- The split `[2] | [2]` packs: one manipulator with each filler. -/
example : MultipleKnapsackFeasible ([(2, 1), (2, 1), (10, 1), (17, 1)], [12, 19], 4) :=
  ⟨[0, 1, 0, 1], by decide, by decide, by decide, by decide⟩

-- `F₂ = 17` does not fit in the first knapsack, of capacity `12`.
example : ¬ (17 ≤ 12) := by decide
-- `F₁ + F₂ = 27` does not fit in the second knapsack, of capacity `19`.
example : ¬ (10 + 17 ≤ 19) := by decide
-- Both manipulators with `F₁` overflow the first knapsack (`14 > 12`).
example : ¬ (2 + 2 + 10 ≤ 12) := by decide

/-- `[1]` is a no-instance of PARTITION, so its knapsack instance is infeasible. -/
example : ¬ MultipleKnapsackFeasible
    (vetoKnapsack (partitionToVeto [1]).1 (partitionToVeto [1]).2.1 0 (1 + 2)) := fun h => by
  have := (vetoKnapsack_feasible_iff (partitionToVeto [1]).1 (partitionToVeto [1]).2.1 0).mp h
  rw [lowOpponent_zero, highOpponent_zero, vetoCount_partitionToVeto_zero,
    vetoCount_partitionToVeto_one, vetoCount_partitionToVeto_two] at this
  obtain ⟨s, hs, he⟩ := (partitionToVeto_sublist_iff [1]).mp this
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
  · rw [List.sublist_nil.mp hs] at he
    simp at he
  · rw [List.sublist_nil.mp hr] at he
    simp at he

/-- The composition with the PARTITION reduction. -/
example (ks : List ℕ) : PartitionFeasible ks ↔ MultipleKnapsackFeasible
    (vetoKnapsack (partitionToVeto ks).1 (partitionToVeto ks).2.1 0
      ((partitionToVeto ks).2.1.length + 2)) := by
  rw [vetoKnapsack_feasible_iff, lowOpponent_zero, highOpponent_zero,
    vetoCount_partitionToVeto_zero, vetoCount_partitionToVeto_one, vetoCount_partitionToVeto_two]
  exact (partitionToVeto_sublist_iff ks).symm

/-- With target `ws.length + 3` the instance is never feasible. -/
example : ¬ MultipleKnapsackFeasible
    (vetoKnapsack (partitionToVeto [1, 1]).1 (partitionToVeto [1, 1]).2.1 0 (2 + 3)) :=
  vetoKnapsack_not_feasible _ _ _

/-! ## A target other than `0` -/

/-- The knapsack instance with different honest weights against the two other candidates
(target `1`, low opponent `0` with `1`, high opponent `2` with `2`, `v = 3`, `W = 3`, `M = 7`):
fillers `(11, 1)`, `(18, 1)`, capacities `W + 2 + M = 12` and `W + 1 + 2 * M = 18`. -/
example : vetoKnapsack [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] [3] 1 3 =
    ([(3, 1), (11, 1), (18, 1)], [12, 18], 3) := by decide

/-- Target `1`: honest vetoes `3` against `1`, `1` against `0`, `2` against `2`; one manipulator
of weight `3`. Vetoing `0` gives totals `4, 3, 2`: `1` loses to `2`. Vetoing `2` gives
`1, 3, 5`: `1` still loses to `0`. So the weight split fails. -/
theorem noSplit : ¬ ∃ s : List ℕ, s.Sublist [3] ∧
    vetoCount [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] 1 <
      vetoCount [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] (lowOpponent 1) + s.sum ∧
    vetoCount [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] 1 <
      vetoCount [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] (highOpponent 1) +
        ([3].sum - s.sum) := by
  rintro ⟨s, hs, h1, h2⟩
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
  · rw [List.sublist_nil.mp hs] at h1 h2
    revert h1 h2
    decide
  · rw [List.sublist_nil.mp hr] at h1 h2
    revert h1 h2
    decide

example : ¬ MultipleKnapsackFeasible
    (vetoKnapsack [([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] [3] 1 (1 + 2)) := fun h =>
  noSplit ((vetoKnapsack_feasible_iff _ [3] 1).mp h)

/-- No ballot by the single manipulator gives candidate `1` strictly fewer vetoes than both
opponents. -/
example : ¬ ∃ T : List (List ℕ), T.length = [3].length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    ∀ c < 3, c ≠ 1 →
      vetoCount ([([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] ++ T.zip [3]) 1 <
        vetoCount ([([0, 2, 1], 3), ([1, 2, 0], 1), ([0, 1, 2], 2)] ++ T.zip [3]) c := by
  rw [exists_ballots_iff_sublist _ _ (by decide)]
  exact noSplit

/-- Target `1`, honest vetoes `2` against `1`, `1` against each of `0` and `2`; manipulators of
weights `2, 2`: one vetoes `0` and one vetoes `2`, giving totals `3, 2, 3`. The knapsack instance
has `W = 4`, `M = 7` (low opponent `0`, high opponent `2`): items `(2, 1), (2, 1)`, fillers
`(10, 1)`, `(17, 1)`, capacities `12`, `19`. -/
example : vetoKnapsack [([0, 2, 1], 2), ([1, 2, 0], 1), ([0, 1, 2], 1)] [2, 2] 1 4 =
    ([(2, 1), (2, 1), (10, 1), (17, 1)], [12, 19], 4) := by decide

/-- The packing `[0, 1, 0, 1]` gives ballots: the manipulator in the first knapsack vetoes `0`,
the one in the second vetoes `2`. -/
example : ∃ T : List (List ℕ), T.length = [2, 2].length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    ∀ c < 3, c ≠ 1 →
      vetoCount ([([0, 2, 1], 2), ([1, 2, 0], 1), ([0, 1, 2], 1)] ++ T.zip [2, 2]) 1 <
        vetoCount ([([0, 2, 1], 2), ([1, 2, 0], 1), ([0, 1, 2], 1)] ++ T.zip [2, 2]) c :=
  (exists_ballots_iff_sublist _ _ (by decide)).mpr ((vetoKnapsack_feasible_iff _ _ 1).mp
    ⟨[0, 1, 0, 1], by decide, by decide, by decide, by decide⟩)

example : ∀ c < 3, c ≠ 1 →
    vetoCount ([([0, 2, 1], 2), ([1, 2, 0], 1), ([0, 1, 2], 1)] ++
      [vetoBallot 0, vetoBallot 2].zip [2, 2]) 1 <
    vetoCount ([([0, 2, 1], 2), ([1, 2, 0], 1), ([0, 1, 2], 1)] ++
      [vetoBallot 0, vetoBallot 2].zip [2, 2]) c := by decide

/-! ## The arithmetic core -/

/-- Honest vetoes `v = 5` against the target and `0` against the others, total manipulator weight
`4`: the target cannot win, and the knapsack instance is infeasible. -/
example : ¬ MultipleKnapsackFeasible (vetoKnapsackOf [2, 2] 5 0 0 (2 + 2)) := fun h => by
  obtain ⟨s, hs, h1, h2⟩ := (vetoKnapsackOf_feasible_iff [2, 2] 5 0 0).mp h
  have := hs.sum_le_sum fun _ _ => Nat.zero_le _
  simp only [List.sum_cons, List.sum_nil] at this h2
  omega

end VetoKnapsackTests
