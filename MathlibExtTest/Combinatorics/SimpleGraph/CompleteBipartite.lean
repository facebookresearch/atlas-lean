/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CompleteBipartite
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-!
# Tests for complete bipartite graphs and edges leaving a vertex set

* The instance decides adjacency in `K_{2,3}`, and `decide` computes its degrees, which agree with
  `degree_completeBipartiteGraph_inl` and `degree_completeBipartiteGraph_inr`.
* `K_{2,3}` is connected; `K_{2,0}`, whose second part is empty, is not, as its vertex `Sum.inl 0`
  has no neighbour.
* In the connected graph `K_{2,3}`, an edge leaves the set of the two vertices of the first part.
-/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.CompleteBipartite

/-! ### Decidable adjacency and degrees -/

example : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 2) := by decide

example : ¬(completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inl 1) := by decide

example : ¬(completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr 1) (Sum.inr 2) := by decide

example : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl 1) = 3 := by decide

example : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr 0) = 2 := by decide

example : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl 1) = 3 := by
  rw [degree_completeBipartiteGraph_inl, Fintype.card_fin]

example : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr 0) = 2 := by
  rw [degree_completeBipartiteGraph_inr, Fintype.card_fin]

/-! ### Connectivity -/

example : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected :=
  connected_completeBipartiteGraph

-- With an empty second part the graph is not connected: `Sum.inl 0` has no neighbour.
example : ¬(completeBipartiteGraph (Fin 2) (Fin 0)).Connected := fun h => by
  have : Nontrivial (Fin 2 ⊕ Fin 0) := ⟨⟨Sum.inl 0, Sum.inl 1, by decide⟩⟩
  have hpos := h.preconnected.degree_pos_of_nontrivial (Sum.inl (0 : Fin 2))
  rw [degree_completeBipartiteGraph_inl, Fintype.card_fin] at hpos
  exact lt_irrefl 0 hpos

/-! ### An edge leaving a vertex set -/

-- In `K_{2,3}`, an edge leaves the first part `{Sum.inl 0, Sum.inl 1}`.
example : ∃ x ∈ Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3),
    ∃ y ∉ Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj x y :=
  connected_completeBipartiteGraph.preconnected.exists_adj_of_mem_of_notMem
    (Set.mem_range_self 0) (v := Sum.inr 0) (by simp)

end MathlibExtTest.Combinatorics.SimpleGraph.CompleteBipartite
