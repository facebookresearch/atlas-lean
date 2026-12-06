/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementInstance) :
    minimumCutLinearArrangementDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementFeasible i := by
  simp [minimumCutLinearArrangementDec, bitDecode_bitEncode]

/-- A vertex missing from the numbering gets the position `n`, one past the last. -/
example : [0, 1].idxOf 5 = 2 := by decide

/-- The numbering `0, 1` of the single edge has one cut position, crossed by one entry. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) : MinimumCutLinearArrangementFeasible
    ((2, [(0, 1)], K) : MinimumCutLinearArrangementInstance) := by
  refine ⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  refine le_trans ?_ hK
  change ([(0, 1)].filter fun e : ℕ × ℕ => ([0, 1].idxOf e.1 ≤ 0 ∧ 0 < [0, 1].idxOf e.2) ∨
    ([0, 1].idxOf e.2 ≤ 0 ∧ 0 < [0, 1].idxOf e.1)).length ≤ 1
  decide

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

/-- The single edge with bound `1` is well formed and feasible: the decision problem accepts. -/
example : minimumCutLinearArrangementDec
    (bitEncode ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MinimumCutLinearArrangementInstance) := by
    unfold WellFormed; decide
  simp [minimumCutLinearArrangementDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- Whatever the numbering, the first vertex of the triangle is joined to both others, so the
first cut position is crossed by two entries. -/
private theorem tri_not_feasible :
    ¬ MinimumCutLinearArrangementFeasible ((3, tri, 1) : MinimumCutLinearArrangementInstance) := by
  rintro ⟨perm, hp, h⟩
  obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
  have h0 := (first_cut tri a rest).trans (h 0 (by decide))
  change _ ≤ 1 at h0
  interval_cases a <;> revert h0 <;> decide

/-- The triangle with bound `1` is well formed but rejected. -/
example : WellFormed ((3, tri, 1) : MinimumCutLinearArrangementInstance) ∧
    minimumCutLinearArrangementDec
      (bitEncode ((3, tri, 1) : MinimumCutLinearArrangementInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [minimumCutLinearArrangementDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The bound `2` suffices for the triangle: the numbering `0, 1, 2` has two crossing entries at
each cut position. -/
example : MinimumCutLinearArrangementFeasible
    ((3, tri, 2) : MinimumCutLinearArrangementInstance) := by
  refine ⟨[0, 1, 2], (show [0, 1, 2].Perm (List.range 3) by decide), fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 := by simp at hj; omega
  rcases this with rfl | rfl <;> decide

/-- The bound must be positive: one vertex with the bound `0` is feasible but malformed. -/
example :
    MinimumCutLinearArrangementFeasible ((1, [], 0) : MinimumCutLinearArrangementInstance) ∧
    ¬ WellFormed ((1, [], 0) : MinimumCutLinearArrangementInstance) :=
  ⟨⟨[0], (show [0].Perm (List.range 1) by decide), fun j hj => absurd hj (by simp)⟩,
    by unfold WellFormed; decide⟩

/-- Entries are counted: an edge listed in both directions is malformed, and both entries cross
the cut of either numbering, so the bound `1` is infeasible. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : MinimumCutLinearArrangementInstance) ∧
    ¬ MinimumCutLinearArrangementFeasible
      ((2, [(0, 1), (1, 0)], 1) : MinimumCutLinearArrangementInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨perm, hp, h⟩
  obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
  have h0 := (first_cut [(0, 1), (1, 0)] a rest).trans (h 0 (by decide))
  change _ ≤ 1 at h0
  interval_cases a <;> revert h0 <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
