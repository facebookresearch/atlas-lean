/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetLineGraphPlanarCubicBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, bitDecode_bitEncode]

/-- The graph with no vertices is the line graph of the graph with no vertices, which is planar,
bipartite and vacuously `3`-regular. -/
private theorem empty_isLineGraph :
    IsLineGraphOfPlanarCubicBipartite (Graph ((0, [], 0) : FeedbackVertexSetInstance)) := by
  have : IsEmpty (⊥ : SimpleGraph (Fin 0)).edgeSet := ⟨fun ⟨e, he⟩ => by simp at he⟩
  exact ⟨0, ⊥, Or.inl (by simp), ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0⟩,
    fun v => v.elim0, ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => a.elim0⟩⟩⟩

/-- The empty instance is well formed and trivially feasible: the decision problem accepts it. -/
example : feedbackVertexSetLineGraphPlanarCubicBipartiteDec (bitEncode ((0, [],
    0) : FeedbackVertexSetInstance)) = true := by
  have hw : WellFormed ((0, [], 0) : FeedbackVertexSetInstance) :=
    ⟨by unfold FeedbackVertexSet.WellFormed; decide, empty_isLineGraph⟩
  have hf : FeedbackVertexSetFeasible ((0, [], 0) : FeedbackVertexSetInstance) :=
    ⟨∅, le_rfl, SimpleGraph.IsAcyclic.of_card_le_two (by
      rw [ENat.card_eq_coe_fintype_card]; simp)⟩
  simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- A single vertex is not the line graph of a `3`-regular graph: its one vertex would be an edge
`u v`, and `u` has a third neighbour `w ≠ v`, so `u w` is a second edge. -/
private theorem single_not_isLineGraph :
    ¬ IsLineGraphOfPlanarCubicBipartite (Graph ((1, [], 0) : FeedbackVertexSetInstance)) := by
  classical
  rintro ⟨m, H, -, -, hreg, ⟨φ⟩⟩
  obtain ⟨e, he⟩ := φ 0
  induction e using Sym2.ind with
  | _ u v =>
    have hu : (H.neighborFinset u).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg u
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (H.neighborFinset u).card) v
    have huw : s(u, w) ∈ H.edgeSet := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    have hsame := φ.symm.injective (Subsingleton.elim (φ.symm ⟨s(u, v), he⟩)
      (φ.symm ⟨s(u, w), huw⟩))
    simp only [Subtype.mk.injEq, Sym2.eq_iff, true_and] at hsame
    rcases hsame with h | ⟨rfl, h⟩
    · exact hwv h.symm
    · subst h
      exact H.irrefl ((SimpleGraph.mem_edgeSet _).mp he)

/-- A single vertex with bound `0` is a well-formed FEEDBACK VERTEX SET instance and feasible, but
it is not the line graph of a planar cubic bipartite graph: the decision problem rejects it. -/
example : FeedbackVertexSet.WellFormed ((1, [], 0) : FeedbackVertexSetInstance) ∧
    FeedbackVertexSetFeasible ((1, [], 0) : FeedbackVertexSetInstance) ∧
    feedbackVertexSetLineGraphPlanarCubicBipartiteDec (bitEncode ((1, [],
        0) : FeedbackVertexSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : FeedbackVertexSetInstance) := fun h =>
    single_not_isLineGraph h.2
  exact ⟨by unfold FeedbackVertexSet.WellFormed; decide,
    ⟨∅, le_rfl, SimpleGraph.IsAcyclic.of_card_le_two (by
      rw [ENat.card_eq_coe_fintype_card]; simp)⟩,
    by simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A repeated edge is malformed for the underlying FEEDBACK VERTEX SET instance. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 0) : FeedbackVertexSetInstance) := fun h =>
  absurd h.1 (by unfold FeedbackVertexSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetLineGraphPlanarCubicBipartiteDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartite
