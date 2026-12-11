/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedNetworkNNITriangle
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-! # The tripod and its first triangle expansion -/

@[expose] public section

namespace Phylogenetics.UnrootedNetworkTest

open UnrootedNetwork

private abbrev tripod : UnrootedNetwork (Fin 3) where
  Vertex := Fin 4
  graph := SimpleGraph.starGraph 3
  connected := SimpleGraph.connected_starGraph _
  leaf := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  leaf_degree x := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    apply SimpleGraph.degree_starGraph_of_ne_center
    exact Fin.ne_of_lt x.castSucc_lt_last
  internal_degree v h := by
    have hv : v = 3 := by
      fin_cases v <;> first | rfl | exact (h ⟨0, rfl⟩).elim | exact (h ⟨1, rfl⟩).elim |
        exact (h ⟨2, rfl⟩).elim
    subst v
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      SimpleGraph.degree_starGraph_center]
    rfl

private theorem center_internal : (3 : tripod.Vertex) ∉ Set.range tripod.leaf := by
  rintro ⟨x, hx⟩
  exact (Fin.ne_of_lt x.castSucc_lt_last) hx

example : tripod.reticulation = 0 := by
  have h := tripod.card_vertex_add_two
  change Nat.card (Fin 4) + 2 = 2 * (Nat.card (Fin 3) + _) at h
  simp only [Nat.card_fin] at h
  omega

example : (tripod.expand 3 center_internal).reticulation = 1 := by
  rw [reticulation_expand]
  have h := tripod.card_vertex_add_two
  change Nat.card (Fin 4) + 2 = 2 * (Nat.card (Fin 3) + _) at h
  simp only [Nat.card_fin] at h
  omega

example : ¬ Relation.ReflTransGen NNI tripod.shape (tripod.expand 3 center_internal).shape := by
  intro h
  have he := reticulation_eq_of_nni_path h
  rw [reticulation_expand] at he
  omega

example : Triangle tripod.shape (tripod.expand 3 center_internal).shape :=
  triangle_expand tripod 3 center_internal

-- The two endpoints have different ranks, so they cannot be joined inside one diameter tier,
-- but the shared whole-network graph does join them.
example : (WantedExt.Biology.NNIDiameterWanted.networkGraph (Fin 3)).Reachable
    tripod.shape (tripod.expand 3 center_internal).shape :=
  (networkGraph_reachable_iff _ _).mpr (.single (Or.inr (Or.inl (triangle_expand _ _ _))))

end Phylogenetics.UnrootedNetworkTest
