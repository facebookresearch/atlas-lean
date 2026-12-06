/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarDefs

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

open MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A graph on at most two vertices has no cycle, since a cycle needs three distinct vertices. -/
private theorem acyclic_of_card_le_two {V : Type} [Fintype V] (hV : Fintype.card V ≤ 2)
    (G : SimpleGraph V) : G.IsAcyclic := by
  intro v c hc
  have h3 := hc.isCircuit.three_le_length
  have h2 := hc.support_nodup.length_le_card
  simp [SimpleGraph.Walk.length_support] at h2
  omega

/-- The one-vertex graph is a tree. -/
private theorem point_isTree : (Cslib.Complexity.Karp.edgeGraph 1 []).IsTree :=
  ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, acyclic_of_card_le_two (by simp) _⟩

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

/-- The one-vertex host and tree. -/
private abbrev point : IsomorphicSpanningTreeInstance := (1, [], 1, [])

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IsomorphicSpanningTreeInstance) :
    isomorphicSpanningTreeThreeStarDec (bitEncode i) = true ↔
      WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  simp [isomorphicSpanningTreeThreeStarDec, bitDecode_bitEncode]

/-- The three-star with one branch is the path `0 - 1 - 2 - 3`. -/
example : threeStarEdges 1 = [(0, 1), (1, 2), (2, 3)] := rfl

/-- The three-star with no branch is the single vertex, so the one-vertex tree is one. -/
private theorem point_wellFormed : WellFormed point :=
  ⟨⟨by decide, by decide, point_isTree⟩, 0, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The one-vertex host spans the one-vertex tree. -/
private theorem point_feasible : IsomorphicSpanningTreeFeasible point :=
  ⟨Graph point, le_rfl, point_isTree, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The decision problem accepts the one-vertex host and tree. -/
example : isomorphicSpanningTreeThreeStarDec (bitEncode point) = true := by
  simp [isomorphicSpanningTreeThreeStarDec, bitDecode_bitEncode, point_wellFormed,
    point_feasible]

/-- A spanning tree has as many vertices as the host, so the one-vertex tree cannot span an
edge. -/
private theorem size_infeasible :
    ¬ IsomorphicSpanningTreeFeasible ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance) := by
  rintro ⟨H, -, -, ⟨e⟩⟩
  have := Fintype.card_congr e.toEquiv
  simp at this

/-- The decision problem rejects the well-formed one-vertex tree in the edge host. -/
example : WellFormed ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeThreeStarDec
      (bitEncode ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance)) = false :=
  ⟨⟨⟨by decide, by decide, point_isTree⟩, 0, ⟨SimpleGraph.Iso.refl⟩⟩,
    by simp [isomorphicSpanningTreeThreeStarDec, bitDecode_bitEncode, size_infeasible]⟩

/-- The single edge as host and tree is feasible for the general problem. -/
example : IsomorphicSpanningTree.WellFormed
      ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    IsomorphicSpanningTreeFeasible ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) :=
  ⟨⟨by decide, by decide, edge_isTree⟩,
    ⟨Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)], le_rfl, edge_isTree, ⟨SimpleGraph.Iso.refl⟩⟩⟩

/-- A three-star has `3 n + 1` vertices, never `2`, so the decision problem rejects the edge
tree. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeThreeStarDec
      (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) := by
    rintro ⟨-, n, ⟨e⟩⟩
    have := Fintype.card_congr e.toEquiv
    simp at this
  exact ⟨hw, by simp [isomorphicSpanningTreeThreeStarDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : isomorphicSpanningTreeThreeStarDec [true] = false := by
  have h : bitDecode (α := IsomorphicSpanningTreeInstance) [true] = none := rfl
  simp [isomorphicSpanningTreeThreeStarDec, h]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
