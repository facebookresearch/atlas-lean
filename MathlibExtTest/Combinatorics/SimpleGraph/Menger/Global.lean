/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Menger.Global

/-! # Tests for the global forms of Menger's theorem -/

open SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

-- In a triangle the vertex theorem applies to adjacent endpoints.
example : ∃ P : Fin 2 ↪ (completeGraph (Fin 3)).Path 0 1, IsInternallyVertexDisjointSTPaths P := by
  have hG : (completeGraph (Fin 3)).IsVertexConnected 2 := by
    refine ⟨by decide, fun S hS ↦ ?_⟩
    have h : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    obtain ⟨v, hv⟩ := h
    have : Nonempty ((↑S : Set (Fin 3))ᶜ : Set (Fin 3)) := ⟨⟨v, Finset.mem_compl.mp hv⟩⟩
    rw [induce_top]
    exact connected_top
  exact isVertexConnected_iff_independent_paths.mp hG 0 1 (by decide)

-- In the two-vertex complete graph the direct edge cannot be counted twice.
example : ¬ (∀ s t : Fin 2, s ≠ t → ∃ P : Fin 2 ↪ (completeGraph (Fin 2)).Path s t,
    IsInternallyVertexDisjointSTPaths P) := by
  intro h
  simpa using (isVertexConnected_iff_independent_paths.mpr h).card_gt

-- The edge criterion has no positive-k requirement, even on an edgeless graph.
example {V : Type*} [Finite V] [Nontrivial V] (s t : V) (hst : s ≠ t) :
    ∃ P : Fin 0 → (⊥ : SimpleGraph V).Path s t, IsEdgeDisjointSTPaths P :=
  isEdgeConnected_iff_edge_disjoint_paths.mp IsEdgeConnected.zero s t hst

-- At one edge the global criterion recovers ordinary reachability.
example {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (h : ∀ s t : V, s ≠ t → ∃ P : Fin 1 → G.Path s t, IsEdgeDisjointSTPaths P) :
    G.Preconnected :=
  isEdgeConnected_one.mp (isEdgeConnected_iff_edge_disjoint_paths.mpr h)
