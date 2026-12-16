/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryDefs

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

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
    isomorphicSpanningTreeFullBinaryDec (bitEncode i) = true ↔
      WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  simp [isomorphicSpanningTreeFullBinaryDec, bitDecode_bitEncode]

/-- The one-vertex tree counts as full binary through the `m = 1` clause. -/
private theorem point_wellFormed : WellFormed point :=
  ⟨⟨by decide, by decide, point_isTree⟩, point_isTree, Or.inl rfl⟩

/-- The one-vertex host spans the one-vertex tree. -/
private theorem point_feasible : IsomorphicSpanningTreeFeasible point :=
  ⟨Graph point, le_rfl, point_isTree, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The decision problem accepts the one-vertex host and tree. -/
example : isomorphicSpanningTreeFullBinaryDec (bitEncode point) = true := by
  simp [isomorphicSpanningTreeFullBinaryDec, bitDecode_bitEncode, point_wellFormed,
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
    isomorphicSpanningTreeFullBinaryDec
      (bitEncode ((2, [(0, 1)], 1, []) : IsomorphicSpanningTreeInstance)) = false :=
  ⟨⟨⟨by decide, by decide, point_isTree⟩, point_isTree, Or.inl rfl⟩,
    by simp [isomorphicSpanningTreeFullBinaryDec, bitDecode_bitEncode, size_infeasible]⟩

/-- A two-vertex tree is not full binary: no vertex has two neighbours. -/
private theorem edge_not_fullBinary :
    ¬ IsFullBinary (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  rintro ⟨-, h | ⟨r, hr, -⟩⟩
  · exact absurd h (by decide)
  · have hlt : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).neighborSet r ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr fun he => by
        have : r ∈ (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).neighborSet r := he ▸ trivial
        simp at this
    have := Set.ncard_lt_ncard hlt
    simp [hr] at this

/-- The single edge as host and tree is feasible for the general problem. -/
example : IsomorphicSpanningTree.WellFormed
      ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    IsomorphicSpanningTreeFeasible ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) :=
  ⟨⟨by decide, by decide, edge_isTree⟩,
    ⟨Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)], le_rfl, edge_isTree, ⟨SimpleGraph.Iso.refl⟩⟩⟩

/-- A full binary tree is required, so the decision problem rejects the edge tree. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) ∧
    isomorphicSpanningTreeFullBinaryDec
      (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : IsomorphicSpanningTreeInstance) :=
    fun h => edge_not_fullBinary h.2
  exact ⟨hw, by simp [isomorphicSpanningTreeFullBinaryDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : isomorphicSpanningTreeFullBinaryDec [true] = false := by
  have h : bitDecode (α := IsomorphicSpanningTreeInstance) [true] = none := rfl
  simp [isomorphicSpanningTreeFullBinaryDec, h]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
