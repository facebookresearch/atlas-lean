/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) :
    minimumCutLinearArrangementUnitDiskGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementUnitDiskGraphsFeasible i := by
  simp [minimumCutLinearArrangementUnitDiskGraphsDec, bitDecode_bitEncode]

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

/-- The unit-disk test `dist ≤ 1` compares the squared coordinate differences with `1`. -/
private theorem dist_le_one_iff (p q : RatCode × RatCode) : dist (point p) (point q) ≤ 1 ↔
    ((p.1.val : ℝ) - q.1.val) ^ 2 + ((p.2.val : ℝ) - q.2.val) ^ 2 ≤ 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_one]
  simp [point, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The centers `(0, 0)` and `(1, 0)`, at distance exactly `1`. -/
private abbrev near : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((1, 0), 1), ((0, 0), 1))]

/-- The centers `(0, 0)` and `(2, 0)`, at distance `2`. -/
private abbrev far : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((2, 0), 1), ((0, 0), 1))]

/-- A rational code is the difference of its numerator parts over its denominator. -/
example : RatCode.val ((0, 3), 2) = -3 / 2 := by norm_num [RatCode.val]

/-- The unit disk graph of `near` is the single edge `0 - 1`: distance `1` counts as adjacent. -/
private theorem near_graph :
    Cslib.Complexity.Karp.edgeGraph near.length [(0, 1)] = unitDiskGraph near := by
  ext u v
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> norm_num [dist_le_one_iff, RatCode.val]

/-- The centers of `far` are more than `1` apart, so its unit disk graph has no edge. -/
private theorem far_graph :
    Cslib.Complexity.Karp.edgeGraph far.length [(0, 1)] ≠ unitDiskGraph far := by
  intro h
  have h01 := congrArg (fun G : SimpleGraph (Fin far.length) => G.Adj 0 1) h
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h01
  norm_num [dist_le_one_iff, RatCode.val] at h01

/-- The centers of `near` are distinct and have positive denominators. -/
private theorem near_ok : (∀ p ∈ near, 0 < p.1.2 ∧ 0 < p.2.2) ∧
    (near.map fun p => (p.1.val, p.2.val)).Nodup :=
  ⟨by decide, by norm_num [RatCode.val]⟩

/-- Three centers `(0, 0)`, `(1/2, 0)` and `(0, 1/2)`, pairwise at most `1` apart. -/
private abbrev triP : List (RatCode × RatCode) :=
  [(((0, 0), 1), ((0, 0), 1)), (((1, 0), 2), ((0, 0), 1)), (((0, 0), 1), ((1, 0), 2))]

/-- The edges of the triangle. -/
private abbrev triE : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- The unit disk graph of `triP` is the triangle. -/
private theorem tri_graph :
    Cslib.Complexity.Karp.edgeGraph triP.length triE = unitDiskGraph triP := by
  ext u v
  simp only [unitDiskGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> norm_num [dist_le_one_iff, RatCode.val]

/-- Two unit disks touching at distance `1`, with bound `1`: the decision problem accepts. -/
example : minimumCutLinearArrangementUnitDiskGraphsDec (bitEncode ((near, [(0, 1)], 1) :
    MinimumCutLinearArrangementUnitDiskGraphsInstance)) = true := by
  have hw : WellFormed ((near, [(0, 1)], 1) : MinimumCutLinearArrangementUnitDiskGraphsInstance) :=
    ⟨near_ok.1, near_ok.2,
        by unfold MinimumCutLinearArrangement.WellFormed toMinimumCutLinearArrangement; decide,
      near_graph⟩
  simp [minimumCutLinearArrangementUnitDiskGraphsDec, bitDecode_bitEncode, hw,
      MinimumCutLinearArrangementUnitDiskGraphsFeasible,
    toMinimumCutLinearArrangement, edge_feasible 1 le_rfl]

/-- Three pairwise touching unit disks form a triangle, whose cutwidth is `2`: the well-formed
bound `1` is rejected. -/
example : WellFormed ((triP, triE, 1) : MinimumCutLinearArrangementUnitDiskGraphsInstance) ∧
    minimumCutLinearArrangementUnitDiskGraphsDec (bitEncode ((triP, triE, 1) :
      MinimumCutLinearArrangementUnitDiskGraphsInstance)) = false :=
  ⟨⟨by decide, by norm_num [RatCode.val],
    by unfold MinimumCutLinearArrangement.WellFormed toMinimumCutLinearArrangement; decide,
    tri_graph⟩, by
    simp [minimumCutLinearArrangementUnitDiskGraphsDec, bitDecode_bitEncode,
        MinimumCutLinearArrangementUnitDiskGraphsFeasible,
      toMinimumCutLinearArrangement, tri_not_feasible]⟩

/-- The edge list must be the unit disk graph: an edge between centers `2` apart is feasible,
but malformed. -/
example : MinimumCutLinearArrangementUnitDiskGraphsFeasible (far, [(0, 1)], 1) ∧
    minimumCutLinearArrangementUnitDiskGraphsDec (bitEncode ((far, [(0, 1)], 1) :
      MinimumCutLinearArrangementUnitDiskGraphsInstance)) = false := by
  have h : ¬ WellFormed ((far, [(0, 1)], 1) : MinimumCutLinearArrangementUnitDiskGraphsInstance) :=
    fun h => far_graph h.2.2.2
  exact ⟨edge_feasible 1 le_rfl, by simp [minimumCutLinearArrangementUnitDiskGraphsDec,
      bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementUnitDiskGraphsDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementUnitDiskGraphsInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementUnitDiskGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs
