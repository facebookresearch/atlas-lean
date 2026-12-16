/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance Graph
  WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ShortestTotalPathLengthSpanningTreeInstance) :
    minimumMaxFlowSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumMaxFlowSpanningTreeFeasible i := by
  simp [minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is a tree. -/
private theorem edge_isTree : (Graph (2, [(0, 1)], 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj : (Graph (2, [(0, 1)], 1)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hset : (Graph (2, [(0, 1)], 1)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · rfl
  · rw [hset]
    simp

/-- On two vertices at most one pair is separated by removing an edge. -/
private theorem edgeFlow_le_one (T : SimpleGraph (Fin 2)) (u v : Fin 2) : edgeFlow T u v ≤ 1 := by
  classical
  unfold edgeFlow
  refine (Finset.card_le_card fun p hp => ?_).trans
    (show (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2).card ≤ 1 by decide)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

/-- The single edge `0 - 1` with bound one. -/
private abbrev yes : ShortestTotalPathLengthSpanningTreeInstance := (2, [(0, 1)], 1)

/-- The single-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The edge is its own spanning tree, with flow at most one on its edge. -/
private theorem yes_feasible : MinimumMaxFlowSpanningTreeFeasible yes :=
  ⟨Graph yes, le_rfl, edge_isTree, fun u v _ => edgeFlow_le_one _ u v⟩

/-- The single-edge instance is accepted. -/
example : minimumMaxFlowSpanningTreeDec (bitEncode yes) = true := by
  simp [minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two vertices and no edge, with bound one. -/
private abbrev no : ShortestTotalPathLengthSpanningTreeInstance := (2, [], 1)

/-- The edgeless two-vertex instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- A disconnected graph has no spanning tree. -/
private theorem no_not_feasible : ¬ MinimumMaxFlowSpanningTreeFeasible no := by
  rintro ⟨T, hle, ht, -⟩
  obtain ⟨p⟩ := ht.1.preconnected 0 1
  cases p with
  | cons h _ => simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using hle h

/-- The edgeless instance is rejected although it is well formed. -/
example : minimumMaxFlowSpanningTreeDec (bitEncode no) = false := by
  simp [minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode, no_not_feasible]

/-- The one-vertex graph is its own spanning tree. -/
private theorem point_feasible : MinimumMaxFlowSpanningTreeFeasible (1, [], 0) :=
  ⟨⊥, bot_le, ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩,
    fun u v h => h.elim⟩

/-- The bound zero is malformed, although the one-vertex instance is feasible. -/
example : MinimumMaxFlowSpanningTreeFeasible (1, [], 0) ∧ ¬ WellFormed (1, [], 0) :=
  ⟨point_feasible, by unfold WellFormed; decide⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)], 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumMaxFlowSpanningTreeDec [true] = false := by
  have h : bitDecode (α := ShortestTotalPathLengthSpanningTreeInstance) [true] = none := rfl
  simp [minimumMaxFlowSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
