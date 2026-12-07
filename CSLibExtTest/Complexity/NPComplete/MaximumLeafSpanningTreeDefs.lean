/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumLeafSpanningTreeInstance) :
    maximumLeafSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  simp [maximumLeafSpanningTreeDec, bitDecode_bitEncode]

/-- The graph on two vertices with the edge `0 - 1` is connected. -/
private theorem edge_connected (es : List (ℕ × ℕ)) (h : (0, 1) ∈ es) :
    (Cslib.Complexity.Karp.edgeGraph 2 es).Connected := by
  have hadj : (Cslib.Complexity.Karp.edgeGraph 2 es).Adj 0 1 := by
    simp [Cslib.Complexity.Karp.edgeGraph, h]
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · rfl

/-- The edge `0 - 1` is a spanning tree of itself in which both ends are leaves. -/
private theorem edge_feasible (es : List (ℕ × ℕ)) (h : [(0, 1)].Sublist es) (K : ℕ)
    (hK : K ≤ 2) : MaximumLeafSpanningTreeFeasible (2, es, K) := by
  refine ⟨[(0, 1)], h, by simp, rfl, edge_connected _ (by simp), Finset.univ, by simpa, ?_⟩
  intro v _
  fin_cases v
  · exact ⟨(0, 1), ⟨by simp, Or.inl rfl⟩, fun e he => List.mem_singleton.mp he.1⟩
  · exact ⟨(0, 1), ⟨by simp, Or.inr rfl⟩, fun e he => List.mem_singleton.mp he.1⟩

/-- The single edge `0 - 1`, asking for two leaves. -/
private abbrev yes : MaximumLeafSpanningTreeInstance := (2, [(0, 1)], 2)

/-- The single edge is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The single edge is accepted with both of its ends as leaves. -/
example : maximumLeafSpanningTreeDec (bitEncode yes) = true := by
  simp [maximumLeafSpanningTreeDec, bitDecode_bitEncode, yes_wellFormed,
    edge_feasible [(0, 1)] (List.Sublist.refl _) 2 le_rfl]

/-- Two vertices and no edge, asking for one leaf. -/
private abbrev noEdge : MaximumLeafSpanningTreeInstance := (2, [], 1)

/-- The edgeless instance on two vertices is well formed. -/
private theorem noEdge_wellFormed : WellFormed noEdge := by unfold WellFormed; decide

/-- Without edges there is no spanning tree on two vertices: it would need one edge. -/
private theorem noEdge_not_feasible : ¬ MaximumLeafSpanningTreeFeasible noEdge := by
  rintro ⟨T, hs, -, hlen, -⟩
  rw [List.sublist_nil.mp hs] at hlen
  simp at hlen

/-- The edgeless instance is rejected although it is well formed. -/
example : maximumLeafSpanningTreeDec (bitEncode noEdge) = false := by
  simp [maximumLeafSpanningTreeDec, bitDecode_bitEncode, noEdge_not_feasible]

/-- The two ends of the single edge are its only possible leaves. -/
private theorem yes_three_not_feasible : ¬ MaximumLeafSpanningTreeFeasible (2, [(0, 1)], 3) := by
  rintro ⟨-, -, -, -, -, L, hL, -⟩
  change 3 ≤ L.card at hL
  have := L.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- The connected one-vertex graph has the empty spanning tree, which has no leaf. -/
private theorem point_feasible_zero : MaximumLeafSpanningTreeFeasible (1, [], 0) :=
  ⟨[], List.Sublist.slnil, List.nodup_nil, rfl,
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩, ∅, le_rfl, by simp⟩

/-- A one-vertex tree has no leaf: no vertex is an endpoint of an entry of the empty tree. -/
private theorem point_not_feasible_one : ¬ MaximumLeafSpanningTreeFeasible (1, [], 1) := by
  rintro ⟨T, hs, -, -, -, L, hL, hleaf⟩
  obtain ⟨v, hv⟩ : L.Nonempty := Finset.card_pos.mp (by simpa using hL)
  obtain ⟨e, ⟨he, -⟩, -⟩ := hleaf v hv
  rw [List.sublist_nil.mp hs] at he
  simp at he

/-- The edge `0 - 1` listed in both directions, asking for one leaf. -/
private abbrev reversed : MaximumLeafSpanningTreeInstance := (2, [(0, 1), (1, 0)], 1)

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed reversed := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected. -/
example : MaximumLeafSpanningTreeFeasible reversed ∧
    maximumLeafSpanningTreeDec (bitEncode reversed) = false :=
  ⟨edge_feasible _ (by decide) 1 (by decide), by
    simp [maximumLeafSpanningTreeDec, bitDecode_bitEncode, reversed_not_wellFormed]⟩

/-- Malformed: no vertex. -/
example : ¬ WellFormed (0, [], 0) := by unfold WellFormed; decide

/-- Malformed: a loop. -/
example : ¬ WellFormed (2, [(1, 1)], 0) := by unfold WellFormed; decide

/-- Malformed: an endpoint out of range. -/
example : ¬ WellFormed (2, [(0, 2)], 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLeafSpanningTreeDec [true] = false := by
  have h : bitDecode (α := MaximumLeafSpanningTreeInstance) [true] = none := rfl
  simp [maximumLeafSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
