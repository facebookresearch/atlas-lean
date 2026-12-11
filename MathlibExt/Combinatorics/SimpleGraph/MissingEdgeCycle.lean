/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A cycle with a prescribed edge outside a spanning subgraph

A path in the spanning subgraph closes up with the missing edge without using a second missing
edge. The spanning subgraph need not itself be a tree.
-/

@[expose] public section

namespace SimpleGraph

/-- Let `H ≤ G` be simple graphs on the same vertex type and `uv` an edge in `G` but not in `H`.
If `u` and `v` are joined in `H`, there is a simple cycle in `G` based at `u` that traverses `uv`
and has no other edges outside `H`. No finiteness assumption is needed.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.5 (fundamental cycles); the path proof also
works when the given spanning subgraph has cycles of its own. -/
theorem exists_cycle_with_only_missingEdge {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    {u v : V} (huv : G.Adj u v) (hmiss : ¬ H.Adj u v) (hpath : H.Reachable v u) :
    ∃ p : G.Walk u u, p.IsCycle ∧ s(u, v) ∈ p.edges ∧
      ∀ e ∈ p.edges, e = s(u, v) ∨ e ∈ H.edgeSet := by
  obtain ⟨q, hq⟩ := hpath.exists_isPath
  let w := q.mapLe hHG
  have he : w.edges = q.edges := q.edges_mapLe_eq_edges hHG
  refine ⟨.cons huv w, (Walk.cons_isCycle_iff w huv).mpr ⟨hq.mapLe _, ?_⟩, by simp, ?_⟩
  · rw [he]
    exact fun hm => hmiss (H.mem_edgeSet.mp (q.edges_subset_edgeSet hm))
  · intro e h
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (q.edges_subset_edgeSet (he ▸ h))

/-- For a walk in a simple graph, any two vertices on its support remain connected after the
deletion of any single edge not traversed by the walk. The walk need not be closed or simple.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.3 (walks and connectedness); derived here. -/
theorem Walk.reachable_deleteEdge_of_mem_support {V : Type*} {G : SimpleGraph V} {a b x y : V}
    (p : G.Walk a b) (hx : x ∈ p.support) (hy : y ∈ p.support) {e : Sym2 V} (he : e ∉ p.edges) :
    (G.deleteEdges {e}).Reachable x y := by
  let q := p.transfer (G.deleteEdges {e}) (fun f hf => by
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet hf, fun heq => he (heq ▸ hf)⟩)
  have hs : q.support = p.support := p.support_transfer ..
  exact q.reachable_of_mem_support (hs ▸ hx) (hs ▸ hy)

end SimpleGraph
