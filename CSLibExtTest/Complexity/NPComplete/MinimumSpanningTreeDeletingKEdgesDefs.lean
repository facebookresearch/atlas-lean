/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumSpanningTreeDeletingKEdgesInstance) :
    minimumSpanningTreeDeletingKEdgesDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumSpanningTreeDeletingKEdgesFeasible i := by
  simp [minimumSpanningTreeDeletingKEdgesDec, bitDecode_bitEncode]

/-- The graph of the single edge `0 - 1` has that one edge. -/
private theorem edgeSet_edge : (edgesGraph 2 [(0, 1, 5)]).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph]

/-- The graph of the single edge `0 - 1` is connected. -/
private theorem connected_edge : (edgesGraph 2 [(0, 1, 5)]).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- The only spanning tree of the single edge `0 - 1` is that edge: the empty edge list leaves
`0` and `1` apart. -/
private theorem spanningTree_edge {T : List (ℕ × ℕ × ℕ)}
    (h : IsSpanningTree 2 [(0, 1, 5)] T) : T = [(0, 1, 5)] := by
  rcases List.sublist_singleton.1 h.1 with rfl | rfl
  · have := h.2.connected.preconnected 0 1
    have hbot : edgesGraph 2 [] = ⊥ := by
      ext u v
      simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph]
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact absurd this (by decide)
  · rfl

/-- The single edge `0 - 1` of weight `5` is a tree. -/
private theorem isSpanningTree_edge : IsSpanningTree 2 [(0, 1, 5)] [(0, 1, 5)] := by
  refine ⟨List.Sublist.refl _, SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_edge, ?_⟩⟩
  rw [Nat.card_coe_set_eq, edgeSet_edge, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Deleting no edge leaves the minimum spanning tree of weight `5`, meeting the bound `5`. -/
example :
    minimumSpanningTreeDeletingKEdgesDec
        (bitEncode ((2, [(0, 1, 5)], 0, 5) : MinimumSpanningTreeDeletingKEdgesInstance)) =
          true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, connected_edge, by decide⟩, [], List.nil_sublist _,
    rfl, [(0, 1, 5)], by simpa using isSpanningTree_edge, fun T' hT' => ?_, le_rfl⟩
  rw [spanningTree_edge (T := T') (by simpa using hT')]

/-- The bound `6` exceeds the weight `5` of the only spanning tree. -/
example :
    minimumSpanningTreeDeletingKEdgesDec
        (bitEncode ((2, [(0, 1, 5)], 0, 6) : MinimumSpanningTreeDeletingKEdgesInstance)) =
          false := by
  have hf : ¬ MinimumSpanningTreeDeletingKEdgesFeasible
      ((2, [(0, 1, 5)], 0, 6) : MinimumSpanningTreeDeletingKEdgesInstance) := by
    rintro ⟨D, -, hD, T, hT, -, hK⟩
    obtain rfl : D = [] := List.eq_nil_of_length_eq_zero hD
    rw [spanningTree_edge (T := T) (by simpa using hT)] at hK
    exact absurd hK (by decide)
  simp [minimumSpanningTreeDeletingKEdgesDec, bitDecode_bitEncode, hf]

/-- A graph that is not connected is malformed: here vertex `2` has no edge. -/
example :
    ¬ WellFormed ((3, [(0, 1, 5)], 0, 1) : MinimumSpanningTreeDeletingKEdgesInstance) := by
  rintro ⟨-, h, -⟩
  obtain ⟨p⟩ := h.preconnected 0 2
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 ≠ 2} (by decide) (by simp)
  have hadj := d.adj
  simp only [Set.mem_ofPred_eq, not_not] at h1 h2
  simp only [edgesGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega

/-- The bound `0` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 5)], 0, 0) : MinimumSpanningTreeDeletingKEdgesInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumSpanningTreeDeletingKEdgesDec [true] = false := by
  have h : bitDecode (α := MinimumSpanningTreeDeletingKEdgesInstance) [true] = none := rfl
  simp [minimumSpanningTreeDeletingKEdgesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
