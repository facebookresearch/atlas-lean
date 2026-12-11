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

end SimpleGraph
