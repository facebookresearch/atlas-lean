/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementGridGraphsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementGridGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance gridEdges)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility of the
converted MINIMUM CUT LINEAR ARRANGEMENT instance. -/
example (i : MinimumCutLinearArrangementGridGraphsInstance) :
    minimumCutLinearArrangementGridGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧
        MinimumCutLinearArrangementFeasible (toMinimumCutLinearArrangementInstance i) := by
  simp [minimumCutLinearArrangementGridGraphsDec, bitDecode_bitEncode]

/-- The numbering `0, 1` of the single edge has one cut position, crossed by one entry. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) : MinimumCutLinearArrangementFeasible
    ((2, [(0, 1)], K) : MinimumCutLinearArrangementInstance) := by
  refine ⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  refine le_trans ?_ hK
  change ([(0, 1)].filter fun e : ℕ × ℕ => ([0, 1].idxOf e.1 ≤ 0 ∧ 0 < [0, 1].idxOf e.2) ∨
    ([0, 1].idxOf e.2 ≤ 0 ∧ 0 < [0, 1].idxOf e.1)).length ≤ 1
  decide

/-- With the bound at least the number of entries, any numbering is feasible: no cut position
is crossed by more entries than there are. -/
private theorem feasible_of_le (i : MinimumCutLinearArrangementInstance)
    (h : i.2.1.length ≤ i.2.2) :
    MinimumCutLinearArrangementFeasible i :=
  ⟨List.range i.1, List.Perm.refl _, fun _ _ => (List.length_filter_le _ _).trans h⟩

/-- The first vertex of a numbering is at position `0` and every other vertex after it, so every
entry joining the first vertex to another one crosses the first cut position. -/
private theorem first_cut (es : List (ℕ × ℕ)) (a : ℕ) (rest : List ℕ) :
    (es.filter fun e => (e.1 = a ∧ e.2 ≠ a) ∨ (e.2 = a ∧ e.1 ≠ a)).length ≤
      (es.filter fun e => ((a :: rest).idxOf e.1 ≤ 0 ∧ 0 < (a :: rest).idxOf e.2) ∨
        ((a :: rest).idxOf e.2 ≤ 0 ∧ 0 < (a :: rest).idxOf e.1)).length := by
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro e he
  simp only [decide_eq_true_eq] at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp [h1, Ne.symm h2]
  · right
    simp [h1, Ne.symm h2]

/-- A numbering of `n > 0` vertices starts with one of them. -/
private theorem perm_cons {n : ℕ} (hn : 0 < n) (perm : List ℕ) (hp : perm.Perm (List.range n)) :
    ∃ a rest, perm = a :: rest ∧ a < n := by
  cases perm with
  | nil => exact absurd hp.length_eq (by simp; omega)
  | cons a rest => exact ⟨a, rest, rfl, List.mem_range.mp (hp.subset List.mem_cons_self)⟩

/-- The sites `(0, 0)` and `(1, 0)` are adjacent in the grid. -/
private abbrev pair : MinimumCutLinearArrangementGridGraphsInstance := ([((0, 0), (0, 0)), ((1, 0),
    (0, 0))], 1)

/-- The four sites of a unit square, `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
private abbrev square : MinimumCutLinearArrangementGridGraphsInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))], 1)

/-- The grid edges of the square form a 4-cycle. -/
example : gridEdges square.1 = [(0, 1), (0, 2), (1, 3), (2, 3)] := by decide

/-- Sites at distance two get no grid edge. -/
example : gridEdges [((0, 0), (0, 0)), ((2, 0), (0, 0))] = [] := by decide

/-- Two adjacent sites with bound `1`: the decision problem accepts. -/
example : minimumCutLinearArrangementGridGraphsDec (bitEncode pair) = true := by
  have hw : WellFormed pair := ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, by decide⟩
  have he : toMinimumCutLinearArrangementInstance pair = (2, [(0, 1)], 1) := by
    unfold toMinimumCutLinearArrangementInstance; decide
  have hf : MinimumCutLinearArrangementFeasible (toMinimumCutLinearArrangementInstance pair) := by
    rw [he]; exact edge_feasible 1 le_rfl
  simp [minimumCutLinearArrangementGridGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Every vertex of the square has two grid neighbors, so whichever vertex comes first, two
edges cross the first cut position: the well-formed bound `1` is rejected. -/
example :
    WellFormed square ∧ minimumCutLinearArrangementGridGraphsDec (bitEncode square) = false := by
  have he : toMinimumCutLinearArrangementInstance square = (4, [(0, 1), (0, 2), (1, 3), (2, 3)],
      1) := by
    unfold toMinimumCutLinearArrangementInstance; decide
  have h :
      ¬ MinimumCutLinearArrangementFeasible (toMinimumCutLinearArrangementInstance square) := by
    rw [he]
    rintro ⟨perm, hp, hcut⟩
    obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
    have h0 := (first_cut [(0, 1), (0, 2), (1, 3), (2, 3)] a rest).trans (hcut 0 (by decide))
    change _ ≤ 1 at h0
    interval_cases a <;> revert h0 <;> decide
  exact ⟨⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, by decide⟩,
    by simp [minimumCutLinearArrangementGridGraphsDec, bitDecode_bitEncode, h]⟩

/-- List entries versus sites: the entries `((1, 0), (0, 0))` and `((2, 1), (0, 0))` both encode the
site `(1, 0)`. The conversion makes two vertices with no edge, which is feasible, but the
instance is malformed. -/
example : MinimumCutLinearArrangementFeasible (toMinimumCutLinearArrangementInstance
      ([((1, 0), (0, 0)), ((2, 1), (0, 0))], 1)) ∧
    ¬ WellFormed ([((1, 0), (0, 0)), ((2, 1), (0, 0))], 1) := by
  have he : toMinimumCutLinearArrangementInstance ([((1, 0), (0, 0)), ((2, 1), (0, 0))], 1) =
      (2, [], 1) := by
    unfold toMinimumCutLinearArrangementInstance; decide
  rw [he]
  exact ⟨feasible_of_le _ (by decide),
    fun h => absurd h.1 (by unfold GridGraphHamiltonianCircuit.WellFormed; decide)⟩

/-- The bound must be positive. -/
example : ¬ WellFormed (pair.1, 0) := fun h => absurd h.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementGridGraphsDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementGridGraphsInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementGridGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementGridGraphs
