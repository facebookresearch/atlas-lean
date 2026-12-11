/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# Tests for the density half-approximation of zero-one knapsack

The main instance has items `(3, 5), (2, 3), (2, 3)` (weight, value) and capacity `4`: the greedy
density prefix is `{0}` of value `5`, the best feasible singleton is also `{0}` of value `5`, and
the verified dynamic program `solve` finds the optimum `6` at `{1, 2}`. The guarantee
`6 ≤ 2 · 5` is checked through `densityHalf_approx` and through the comparison with `solve`.

Further cases: ties between singletons, a capacity below every weight (empty fallback), capacity
zero, the empty item list, an instance where only the singleton is good (the family
`(1, 2), (W, W)`, for which the prefix alone loses a factor `W / 2`), an instance where only the
prefix is good, and an overweight item of highest density, which stops the prefix at once and is
an infeasible singleton when items heavier than the capacity are not discarded.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensityHalf

open Cslib.Algorithms.Lean.TimeM.Knapsack

/-- With a zero-weight, zero-value item, the cross-product density comparison can leave a
low-density item first. At capacity `3` both candidates are worth `1`, below half the optimum. -/
example : let xs : List Item := [⟨3, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]
    (densityOrder xs 3).map Fin.val = [0, 1, 2, 3, 4] ∧
    totalValue xs (greedyPrefix xs 3) = 1 ∧ totalValue xs (bestSingleton xs 3) = 1 ∧
    (densityHalf xs 3).value = 1 ∧ (solve xs 3).ret.value = 3 := by
  decide +kernel

/-- Items `(3, 5), (2, 3), (2, 3)`. -/
def items₄ : List Item := [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩]

theorem pos₄ : ∀ x ∈ items₄, 0 < x.weight := by decide

/-- The prefix takes item `0` and stops at item `1`, which no longer fits. -/
example : greedyPrefix items₄ 4 = {⟨0, by decide⟩} ∧
    totalValue items₄ (greedyPrefix items₄ 4) = 5 := by
  decide +kernel

/-- The best feasible singleton is item `0`, of value `5`. -/
example : bestSingleton items₄ 4 = {⟨0, by decide⟩} ∧
    totalValue items₄ (bestSingleton items₄ 4) = 5 := by
  decide +kernel

/-- On the tie `5 = 5` the prefix is returned. -/
example : (densityHalf items₄ 4).chosen = {⟨0, by decide⟩} ∧
    (densityHalf items₄ 4).value = 5 := by
  decide +kernel

/-- The optimum is `6`, at `{1, 2}`. -/
example : (solve items₄ 4).ret.value = 6 ∧
    (solve items₄ 4).ret.chosen = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  decide

/-- The guarantee for the optimal set `{1, 2}`: `6 ≤ 2 · 5`. -/
example : totalValue items₄ {⟨1, by decide⟩, ⟨2, by decide⟩} ≤ 2 * (densityHalf items₄ 4).value :=
  densityHalf_approx items₄ pos₄ 4 (by unfold Feasible; decide)

/-- The comparison with the exact optimum of `solve`, in both directions. -/
example : (solve items₄ 4).ret.value ≤ 2 * (densityHalf items₄ 4).value ∧
    (densityHalf items₄ 4).value ≤ (solve items₄ 4).ret.value :=
  ⟨solve_value_le_two_mul_densityHalf items₄ pos₄ 4, densityHalf_value_le_solve items₄ 4⟩

/-- The returned set is feasible and its reported value is its total value. -/
example : Feasible items₄ 4 (densityHalf items₄ 4).chosen ∧
    (densityHalf items₄ 4).value = totalValue items₄ (densityHalf items₄ 4).chosen :=
  ⟨densityHalf_feasible items₄ 4, densityHalf_value items₄ 4⟩

/-- Equal values with different sets: the prefix `{0, 1}` and the singleton `{2}` are both worth
`4`, and the prefix is returned. -/
example : greedyPrefix [⟨1, 2⟩, ⟨1, 2⟩, ⟨2, 4⟩] 2 = {⟨0, by decide⟩, ⟨1, by decide⟩} ∧
    bestSingleton [⟨1, 2⟩, ⟨1, 2⟩, ⟨2, 4⟩] 2 = {⟨2, by decide⟩} ∧
    (densityHalf [⟨1, 2⟩, ⟨1, 2⟩, ⟨2, 4⟩] 2).chosen = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  decide +kernel

/-- The prefix stops at the first item that does not fit, even if a later item would fit: with
items `(2, 4), (3, 3), (1, 1)` and capacity `3` it is `{0}`, not `{0, 2}`. -/
example : greedyPrefix [⟨2, 4⟩, ⟨3, 3⟩, ⟨1, 1⟩] 3 = {⟨0, by decide⟩} ∧
    (densityHalf [⟨2, 4⟩, ⟨3, 3⟩, ⟨1, 1⟩] 3).value = 4 := by
  decide +kernel

/-- The returned set is not optimal here: `5 < 6`. -/
example : (densityHalf items₄ 4).value < (solve items₄ 4).ret.value := by decide

/-- Capacity `6`: the prefix takes items `0` and `1`, of value `8`, which is optimal. -/
example : greedyPrefix items₄ 6 = {⟨0, by decide⟩, ⟨1, by decide⟩} ∧
    (densityHalf items₄ 6).value = 8 ∧ (solve items₄ 6).ret.value = 8 := by
  decide +kernel

/-- Capacity `2`: item `0` is discarded; the prefix and the singleton are item `1`. -/
example : greedyPrefix items₄ 2 = {⟨1, by decide⟩} ∧ bestSingleton items₄ 2 = {⟨1, by decide⟩} ∧
    (densityHalf items₄ 2).value = 3 := by
  decide +kernel

/-- Capacity `1`: every item is discarded, and both candidates are empty. -/
example : greedyPrefix items₄ 1 = ∅ ∧ bestSingleton items₄ 1 = ∅ ∧
    (densityHalf items₄ 1).value = 0 := by
  decide +kernel

/-- Capacity `0`. -/
example : (densityHalf items₄ 0).chosen = ∅ ∧ (densityHalf items₄ 0).value = 0 := by
  decide +kernel

/-- The empty item list. -/
example : (densityHalf [] 3).value = 0 := by decide +kernel

/-- Two singletons of equal value: the first one in index order is chosen. -/
example : bestSingleton [⟨2, 3⟩, ⟨1, 3⟩, ⟨1, 1⟩] 2 = {⟨0, by decide⟩} := by decide +kernel

/-- A later, strictly more valuable singleton replaces an earlier one. -/
example : bestSingleton [⟨1, 1⟩, ⟨2, 3⟩, ⟨5, 9⟩] 2 = {⟨1, by decide⟩} := by decide +kernel

/-- **The prefix alone loses a factor `W / 2`.** For every `W > 2` and the items `(1, 2), (W, W)`
the prefix is worth `2` while the second item alone is feasible and worth `W`. -/
example (W : Nat) (hW : 2 < W) :
    totalValue [⟨1, 2⟩, ⟨W, W⟩] (greedyPrefix [⟨1, 2⟩, ⟨W, W⟩] W) = 2 ∧
      W ≤ (solve [⟨1, 2⟩, ⟨W, W⟩] W).ret.value := by
  obtain ⟨-, hpre, hfeas, hval⟩ := greedyPrefix_loss W hW
  exact ⟨hpre, hval ▸ (solve_correct _ W).2.2 _ hfeas⟩

/-- At `W = 10` the singleton wins: the prefix is worth `2`, the result `10`, the optimum `10`. -/
example : totalValue [⟨1, 2⟩, ⟨10, 10⟩] (greedyPrefix [⟨1, 2⟩, ⟨10, 10⟩] 10) = 2 ∧
    (densityHalf [⟨1, 2⟩, ⟨10, 10⟩] 10).chosen = {⟨1, by decide⟩} ∧
    (densityHalf [⟨1, 2⟩, ⟨10, 10⟩] 10).value = 10 ∧
    (solve [⟨1, 2⟩, ⟨10, 10⟩] 10).ret.value = 10 := by
  decide +kernel

/-- **The singleton alone is not enough.** Three unit items: the singleton is worth `1`, the
prefix takes all three. -/
example : totalValue [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] (bestSingleton [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] 3) = 1 ∧
    (densityHalf [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] 3).value = 3 := by
  decide +kernel

/-- An item heavier than the capacity with the highest density. -/
def heavy : List Item := [⟨5, 100⟩, ⟨1, 1⟩]

/-- **Discarding overweight items matters.** Without discarding, the density order puts the
overweight item `0` first, so the prefix along it stops at once and is empty, and the most
valuable item `0` is not a feasible singleton. With discarding, the result is item `1`, which is
optimal. -/
example : (List.finRange heavy.length).insertionSort (DensityGE heavy) =
      [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    densityPrefix heavy ((List.finRange heavy.length).insertionSort (DensityGE heavy)) 4 = ∅ ∧
    (List.finRange heavy.length).argmax (fun j => (heavy.get j).value) = some ⟨0, by decide⟩ ∧
    ¬ Feasible heavy 4 {⟨0, by decide⟩} ∧
    (densityHalf heavy 4).chosen = {⟨1, by decide⟩} ∧ (solve heavy 4).ret.value = 1 := by
  unfold Feasible
  decide +kernel

end CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensityHalf
