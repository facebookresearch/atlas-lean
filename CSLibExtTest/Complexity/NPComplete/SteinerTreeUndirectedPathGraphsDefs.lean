/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)

/-- The single edge `{0, 1}` of weight `1` with both ends as terminals and the budget `B`. -/
private abbrev edge (B : ℕ) : SteinerTreeInstance := (2, [(0, 1, 1)], [0, 1], B)

private theorem edge_adj : (SteinerTree.Graph (edge 1) (edge 1).2.1).Adj 0 1 := by
  simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge joins the two terminals within the budget `1`. -/
private theorem edge_feasible : SteinerTreeFeasible (edge 1) := by
  refine ⟨[(0, 1, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
  intro a ha ha' b hb hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact edge_adj.reachable
  · exact edge_adj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- With an edge `{0, 1}` and an isolated vertex `2`, no sublist of the edges joins the
terminals `0` and `2`. -/
private theorem split3_not_feasible :
    ¬ SteinerTreeFeasible ((3, [(0, 1, 1)], [0, 2], 1) : SteinerTreeInstance) := by
  rintro ⟨T, hT, -, -, hreach⟩
  obtain ⟨p⟩ := (hreach 0 (by simp) (by decide) 2 (by simp) (by decide)).symm
  rcases List.sublist_singleton.1 hT with rfl | rfl <;>
    cases p with
    | cons h _ => simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The single edge is an undirected path graph: both vertices get the one-node path of a
one-node tree. -/
private theorem edge_isUndirectedPathGraph :
    IsUndirectedPathGraph (SteinerTree.Graph (edge 1) (edge 1).2.1) := by
  refine ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, fun _ => {0},
    fun _ => ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩, fun u v huv => ?_⟩
  simp only [Finset.inter_self, Finset.singleton_nonempty, iff_true]
  show (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeUndirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode]

/-- The single edge is accepted with the budget `1`. -/
example : steinerTreeUndirectedPathGraphsDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by unfold SteinerTree.WellFormed; decide, by decide, edge_isUndirectedPathGraph, by decide,
      by decide⟩
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode, hw, edge_feasible]

/-- An isolated terminal cannot be joined: rejected. -/
example : steinerTreeUndirectedPathGraphsDec
    (bitEncode ((3, [(0, 1, 1)], [0, 2], 1) : SteinerTreeInstance)) = false := by
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode, split3_not_feasible]

/-- Every edge must have weight `1`, and the budget must be positive. -/
example : ¬ WellFormed ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance) ∧
    ¬ WellFormed (edge 0) :=
  ⟨fun h => absurd (h.2.1 (0, 1, 2) (by simp)) (by decide), fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
