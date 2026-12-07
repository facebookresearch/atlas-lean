/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LargestCommonSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The single edge `0 - 1` on two vertices has exactly that one edge. -/
private theorem edge_edgeSet :
    (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    revert a b
    decide

/-- A subgraph of a graph without edges has no edges. -/
private theorem edgeSet_eq_empty {n : ℕ} {G H : SimpleGraph (Fin n)} (hle : G ≤ H)
    (hH : ∀ a b, ¬ H.Adj a b) : G.edgeSet = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simpa using fun h => hH a b (hle h)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LargestCommonSubgraphInstance) :
    largestCommonSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ LargestCommonSubgraphFeasible i := by
  simp [largestCommonSubgraphDec, bitDecode_bitEncode]

/-- Two copies of the edge share a common subgraph with one edge. -/
private theorem edges_feasible :
    LargestCommonSubgraphFeasible ((2, [(0, 1)], 2, [(0, 1)], 1) :
      LargestCommonSubgraphInstance) := by
  refine ⟨Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)], Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)],
    le_rfl, le_rfl, rfl, ?_, ⟨SimpleGraph.Iso.refl⟩⟩
  rw [edge_edgeSet, Set.ncard_singleton]

/-- The decision problem accepts two copies of the edge with bound `1`. -/
example : largestCommonSubgraphDec
    (bitEncode ((2, [(0, 1)], 2, [(0, 1)], 1) : LargestCommonSubgraphInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, [(0, 1)], 1) : LargestCommonSubgraphInstance) := by
    unfold WellFormed; decide
  simp [largestCommonSubgraphDec, bitDecode_bitEncode, hw, edges_feasible]

/-- A graph without edges shares no edge with anything. -/
private theorem empty_infeasible :
    ¬ LargestCommonSubgraphFeasible ((2, [(0, 1)], 2, [], 1) : LargestCommonSubgraphInstance) := by
  rintro ⟨G', H', -, hH, heq, hK, -⟩
  have h0 : H'.edgeSet = ∅ :=
    edgeSet_eq_empty hH (fun a b h => by simp [GraphH, Cslib.Complexity.Karp.edgeGraph] at h)
  rw [heq, h0, Set.ncard_empty] at hK
  exact absurd hK (by decide)

/-- The decision problem rejects the well-formed pair of an edge and an edgeless graph. -/
example : WellFormed ((2, [(0, 1)], 2, [], 1) : LargestCommonSubgraphInstance) ∧
    largestCommonSubgraphDec
      (bitEncode ((2, [(0, 1)], 2, [], 1) : LargestCommonSubgraphInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [largestCommonSubgraphDec, bitDecode_bitEncode, empty_infeasible]

/-- The two subgraphs live on all vertices of their graphs, so the vertex counts must agree: the
edge is not a common subgraph of the edge and the edge plus an isolated vertex. -/
private theorem sizes_infeasible :
    ¬ LargestCommonSubgraphFeasible ((2, [(0, 1)], 3, [(0, 1)], 1) :
      LargestCommonSubgraphInstance) := by
  rintro ⟨G', H', -, -, -, -, ⟨e⟩⟩
  have := Fintype.card_congr e.toEquiv
  simp at this

/-- The decision problem rejects that well-formed instance. -/
example : WellFormed ((2, [(0, 1)], 3, [(0, 1)], 1) : LargestCommonSubgraphInstance) ∧
    largestCommonSubgraphDec
      (bitEncode ((2, [(0, 1)], 3, [(0, 1)], 1) : LargestCommonSubgraphInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [largestCommonSubgraphDec, bitDecode_bitEncode, sizes_infeasible]

/-- With bound `0` the empty subgraphs satisfy feasibility on their own. -/
private theorem zero_feasible :
    LargestCommonSubgraphFeasible ((2, [(0, 1)], 2, [(0, 1)], 0) :
      LargestCommonSubgraphInstance) :=
  ⟨⊥, ⊥, bot_le, bot_le, rfl, Nat.zero_le _, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Well-formedness requires a positive bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)], 0) : LargestCommonSubgraphInstance) ∧
    largestCommonSubgraphDec
      (bitEncode ((2, [(0, 1)], 2, [(0, 1)], 0) : LargestCommonSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)], 0) : LargestCommonSubgraphInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [largestCommonSubgraphDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge of the second graph listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1), (1, 0)], 1) : LargestCommonSubgraphInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : largestCommonSubgraphDec [true] = false := by
  have h : bitDecode (α := LargestCommonSubgraphInstance) [true] = none := rfl
  simp [largestCommonSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph
