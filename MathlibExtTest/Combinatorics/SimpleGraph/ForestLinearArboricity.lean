/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ForestLinearArboricity
import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Linear-forest partitions at disconnected, empty, and cyclic inputs -/

namespace SimpleGraph.ForestLinearArboricityTests

-- Isolated vertices cannot be mistaken for the leaf endpoint in an edge-removal
-- step. Here there are two of them and a single nonempty path component.
private abbrev oneEdge := edge (0 : Fin 4) 1
example : IsLeast {k : ℕ | ∃ F : Fin k → SimpleGraph (Fin 4),
    oneEdge.IsLinearForestPartition F} 1 := by
  have sub : oneEdge ≤ starGraph (0 : Fin 4) :=
    (edge_le_iff _).mpr (Or.inr (by decide))
  have ac := (isTree_starGraph (0 : Fin 4)).isAcyclic.anti sub
  have val : oneEdge.maxDegree = 1 := by
    have lo : oneEdge.degree 0 > 0 := (oneEdge.degree_pos_iff_exists_adj 0).mpr
      ⟨1, (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩, by decide⟩⟩
    have hi : oneEdge.maxDegree ≤ 1 := oneEdge.maxDegree_le_of_forall_degree_le _ (by
      intro v; apply Finset.card_le_one.mpr; intro a ha b hb
      have aa := (oneEdge.mem_neighborFinset v a).mp ha
      have ab := (oneEdge.mem_neighborFinset v b).mp hb
      rw [edge_adj] at aa ab; grind)
    have := oneEdge.degree_le_maxDegree 0; omega
  simpa only [val] using ac.isLeast_linearArboricity

-- Fin 0 really does index a partition of an edgeless graph, even on an empty vertex type.
example : ∃ F : Fin 0 → SimpleGraph (Fin 0), (⊥ : SimpleGraph (Fin 0)).IsLinearForestPartition F :=
  ((isAcyclic_bot (V := Fin 0)).linearForestPartition_iff 0).mpr (by decide)

-- The degree-only upper bound needs the forest assumption: a triangle has maximum degree
-- two, but one linear forest cannot contain the triangle.
example : (completeGraph (Fin 3)).maxDegree = 2 ∧
    ¬ ∃ F : Fin 1 → SimpleGraph (Fin 3), (completeGraph (Fin 3)).IsLinearForestPartition F := by
  refine ⟨by decide, ?_⟩
  rintro ⟨F,h⟩
  have sub : completeGraph (Fin 3) ≤ F 0 := by
    intro a b edge
    obtain ⟨i, hi, _⟩ := h.uniqueClass edge
    exact Subsingleton.elim i (0 : Fin 1) ▸ hi
  have tree : (completeGraph (Fin 3)).IsTree := ⟨connected_top, (h.linear 0).1.anti sub⟩
  have size := tree.card_edgeFinset
  exact (by decide : ¬ (completeGraph (Fin 3)).edgeFinset.card + 1 = Fintype.card (Fin 3)) size

end SimpleGraph.ForestLinearArboricityTests
