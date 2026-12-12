/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.WhitneyConnectivity

open SimpleGraph

-- A triangle stays connected even after deleting the edge between the two specified vertices.
example : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Reachable 0 1 := by
  have h : (⊤ : SimpleGraph (Fin 3)).IsVertexConnected 2 := by
    refine ⟨by decide, fun S hS ↦ ?_⟩
    have : Nonempty (↑(S : Set (Fin 3))ᶜ) := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_compl_set]
      simpa using (show S.card < 3 by omega))
    rw [induce_top]
    exact connected_top
  apply ((whitney_connectivity_inequalities _ 2).1 h) 0 1
  simp

-- On two isolated vertices, even the first positive connectivity threshold is impossible.
example : ¬ (⊥ : SimpleGraph (Fin 2)).IsEdgeConnected 1 := by
  intro h
  have := (whitney_connectivity_inequalities (⊥ : SimpleGraph (Fin 2)) 1).2 h
  simp at this
