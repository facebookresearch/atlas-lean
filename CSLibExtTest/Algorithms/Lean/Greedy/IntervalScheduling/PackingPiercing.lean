/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.IntervalScheduling.PackingPiercing
import Mathlib.Data.Fin.VecNotation

/-! Touching and nested intervals, a singleton, a repeated label, and degenerate families. -/

namespace Cslib.Algorithms.Lean.IntervalPiercing.Tests

-- Labels 0 and 1 meet at 2; 4 and 5 meet at 7. Label 3 contains several shorter intervals.
private def leftEnd : Fin 6 → ℤ := ![-1, 2, 4, 0, 5, 7]
private def rightEnd : Fin 6 → ℤ := ![2, 3, 4, 9, 7, 8]
private def input : List (Fin 6) := [5, 3, 1, 4, 2, 0, 2]
private theorem valid : ∀ i ∈ input, leftEnd i ≤ rightEnd i := by decide

private theorem selected : greedyPacking leftEnd rightEnd input = {0, 2, 4} := by
  unfold greedyPacking
  have order : input.mergeSort (fun a b => decide (rightEnd a ≤ rightEnd b)) =
      [0, 1, 2, 2, 4, 5, 3] := by
    let cmp := fun a b : Fin 6 => decide (rightEnd a ≤ rightEnd b)
    apply List.Perm.eq_of_pairwise (le := fun a b => rightEnd a ≤ rightEnd b)
    · intro a b _ _; exact (by decide : ∀ i j, rightEnd i ≤ rightEnd j →
          rightEnd j ≤ rightEnd i → i = j) a b
    · simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp)
        (by decide) (by decide) input
    · decide
    · exact (List.mergeSort_perm input cmp).trans (by decide)
  rw [order, greedyPackingSorted.eq_2]
  change insert 0 (greedyPackingSorted leftEnd rightEnd [2, 2, 4, 5]) = _
  rw [greedyPackingSorted.eq_2]
  change insert 0 (insert 2 (greedyPackingSorted leftEnd rightEnd [4, 5])) = _
  rw [greedyPackingSorted.eq_2]
  change insert 0 (insert 2 (insert 4 (greedyPackingSorted leftEnd rightEnd []))) = _
  rw [greedyPackingSorted.eq_1]; decide
private theorem endpoints : (greedyPacking leftEnd rightEnd input).image rightEnd = {2, 4, 7} := by
  rw [selected]; decide

example : IsPacking leftEnd rightEnd input {0, 2, 4} ∧
    Pierces leftEnd rightEnd input {2, 4, 7} := by
  obtain ⟨p, h, _⟩ := greedyPacking_certificate leftEnd rightEnd input valid
  exact ⟨selected ▸ p, endpoints ▸ h⟩

-- The certificate excludes *every* set of two piercing points, not just subsets of right endpoints.
example {X : Finset ℤ} (h : Pierces leftEnd rightEnd input X) : 3 ≤ X.card := by
  have p := (greedyPacking_certificate leftEnd rightEnd input valid).1
  have low := p.card_le_of_pierces h
  rw [selected] at low
  exact low

-- A different order and a different multiplicity of label 2 describe the same family.
example : (greedyPacking leftEnd rightEnd [0, 1, 2, 3, 4, 5]).card = 3 := by
  have same : ∀ i, i ∈ input ↔ i ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  rw [← card_greedyPacking_eq_of_mem_iff leftEnd rightEnd valid same, selected]; decide

-- Equal endpoints make a valid singleton interval: two different labels at the same
-- singleton still require exactly one point and cannot make a two-interval packing.
example : (greedyPacking (fun _ : Bool => (0 : ℤ)) (fun _ => 0) [true, false]).card = 1 := by
  unfold greedyPacking
  rw [List.mergeSort_pair]
  change (greedyPackingSorted (fun _ : Bool => (0 : ℤ)) (fun _ => 0) [true, false]).card = 1
  rw [greedyPackingSorted.eq_2]
  change (insert true (greedyPackingSorted (fun _ : Bool => (0 : ℤ)) (fun _ => 0) [])).card = 1
  rw [greedyPackingSorted.eq_1]; decide

example (lo hi : ℕ → ℤ) : greedyPacking lo hi [] = ∅ := by
  rw [greedyPacking, List.mergeSort_nil, greedyPackingSorted.eq_1]

-- Nonempty intervals are an actual hypothesis. No set can pierce the reversed [2,1].
example (X : Finset ℤ) : ¬ Pierces (fun _ : Unit => (2 : ℤ)) (fun _ => 1) [()] X := by
  intro h; obtain ⟨x, _, hx⟩ := h () (.head _)
  exact (show ¬ (2 : ℤ) ≤ 1 by decide) (hx.1.trans hx.2)

-- Validity matters even for the count: [0,0] and the reversed [1,0] tie at the right
-- endpoint. Visiting them in opposite orders gives different counts on the same two labels.
example :
    let lo := fun i : Bool => if i then (1 : ℕ) else 0
    let hi := fun _ : Bool => (0 : ℕ)
    (greedyPacking lo hi [false, true]).card = 2 ∧
      (greedyPacking lo hi [true, false]).card = 1 := by
  intro lo hi
  simp only [greedyPacking, List.mergeSort_pair, hi, le_refl, decide_true, ite_true]
  constructor
  · rw [greedyPackingSorted.eq_2]
    change (insert false (greedyPackingSorted lo hi [true])).card = 2
    rw [greedyPackingSorted.eq_2]
    change (insert false (insert true (greedyPackingSorted lo hi []))).card = 2
    rw [greedyPackingSorted.eq_1]; decide
  · rw [greedyPackingSorted.eq_2]
    change (insert true (greedyPackingSorted lo hi [])).card = 1
    rw [greedyPackingSorted.eq_1]; decide

end Cslib.Algorithms.Lean.IntervalPiercing.Tests
