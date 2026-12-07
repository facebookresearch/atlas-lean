/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A graph on at most two vertices has no cycle, since a cycle needs three distinct vertices. -/
private theorem acyclic_of_card_le_two {V : Type} [Fintype V] (hV : Fintype.card V ≤ 2)
    (G : SimpleGraph V) : G.IsAcyclic := by
  intro v c hc
  have h3 := hc.isCircuit.three_le_length
  have h2 := hc.support_nodup.length_le_card
  simp [SimpleGraph.Walk.length_support] at h2
  omega

/-- The edge-list graph of a single edge on two vertices is a tree. -/
private theorem edge_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  refine ⟨⟨fun u v => ?_⟩, acyclic_of_card_le_two (by simp) _⟩
  have r : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Reachable 0 1 :=
    SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  fin_cases u <;> fin_cases v
  · rfl
  · exact r
  · exact r.symm
  · rfl

/-- A graph without edges on two vertices is not connected, hence not a tree. -/
private theorem not_isTree_of_no_adj (G : SimpleGraph (Fin 2)) (h : ∀ u v, ¬ G.Adj u v) :
    ¬ G.IsTree := by
  intro ht
  have hbot : G = ⊥ := by
    ext u v
    simpa using h u v
  have := ht.connected.preconnected 0 1
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

/-- The single edge `0 - 1` as both host and tree. -/
private abbrev edge : IsomorphicSpanningTreeInstance := (2, [(0, 1)], 2, [(0, 1)])

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IsomorphicSpanningTreeInstance) :
    isomorphicSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  simp [isomorphicSpanningTreeDec, bitDecode_bitEncode]

/-- The edge is its own spanning tree. -/
private theorem edge_feasible : IsomorphicSpanningTreeFeasible edge :=
  ⟨Graph edge, le_rfl, edge_isTree, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The decision problem accepts the edge as host and tree. -/
example : isomorphicSpanningTreeDec (bitEncode edge) = true := by
  have hw : WellFormed edge := ⟨by decide, by decide, edge_isTree⟩
  simp [isomorphicSpanningTreeDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Two isolated host vertices have no spanning tree at all. -/
private theorem isolated_infeasible :
    ¬ IsomorphicSpanningTreeFeasible ((2, [], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) := by
  rintro ⟨H, hle, ht, -⟩
  refine not_isTree_of_no_adj H (fun u v huv => ?_) ht
  have := hle huv
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- The decision problem rejects the well-formed edge tree in two isolated host vertices. -/
example : WellFormed ((2, [], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeDec
      (bitEncode ((2, [], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance)) = false :=
  ⟨⟨by decide, by decide, edge_isTree⟩,
    by simp [isomorphicSpanningTreeDec, bitDecode_bitEncode, isolated_infeasible]⟩

/-- A spanning tree has as many vertices as the host, so a one-vertex tree cannot span an edge. -/
private theorem size_infeasible :
    ¬ IsomorphicSpanningTreeFeasible ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance) := by
  rintro ⟨H, -, -, ⟨e⟩⟩
  have := Fintype.card_congr e.toEquiv
  simp at this

/-- The one-vertex graph is a tree. -/
private theorem point_isTree : (Cslib.Complexity.Karp.edgeGraph 1 []).IsTree :=
  ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, acyclic_of_card_le_two (by simp) _⟩

/-- The decision problem rejects the well-formed one-vertex tree in the edge host. -/
example : WellFormed ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeDec
      (bitEncode ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance)) = false :=
  ⟨⟨by decide, by decide, point_isTree⟩,
    by simp [isomorphicSpanningTreeDec, bitDecode_bitEncode, size_infeasible]⟩

/-- A host edge listed in both directions draws the same graph, so feasibility alone holds. -/
private theorem doubled_feasible :
    IsomorphicSpanningTreeFeasible ((2, [(0, 1), (1, 0)], 2, [(0, 1)]) :
      IsomorphicSpanningTreeInstance) := by
  refine ⟨Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)], fun u v h => ?_, edge_isTree,
    ⟨SimpleGraph.Iso.refl⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

/-- Well-formedness rejects the doubled host edge, and so does the decision problem. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeDec (bitEncode ((2, [(0, 1), (1, 0)], 2, [(0, 1)]) :
      IsomorphicSpanningTreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, [(0, 1)]) :
      IsomorphicSpanningTreeInstance) := fun h => absurd h.1 (by decide)
  exact ⟨hw, by simp [isomorphicSpanningTreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the tree list must draw a tree, and two isolated vertices do not. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, []) : IsomorphicSpanningTreeInstance) :=
  fun h => not_isTree_of_no_adj _ (fun u v huv => by
    simp [TreeGraph, Cslib.Complexity.Karp.edgeGraph] at huv) h.2.2

/-- A lone continuation bit is a truncated instance encoding. -/
example : isomorphicSpanningTreeDec [true] = false := by
  have h : bitDecode (α := IsomorphicSpanningTreeInstance) [true] = none := rfl
  simp [isomorphicSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
