/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FiedlerSeparator
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph Finset EndpointMapMultigraph

-- In P₄ deletion of 1 separates 0 and 2. The missing edge from 1 to 3 makes the spectral
-- bound strict, although the order and size of the separator alone would give only ≤ 1.
private abbrev D : Finset (Fin 4) := {1}

private lemma cut : ¬ ((pathGraph 4).induce (D : Set (Fin 4))ᶜ).Preconnected := by
  let a : ↥(D : Set (Fin 4))ᶜ := ⟨0, by decide⟩
  let b : ↥(D : Set (Fin 4))ᶜ := ⟨2, by decide⟩
  have : Nontrivial ↥(D : Set (Fin 4))ᶜ := ⟨a, b, fun h => by
    have := congrArg Subtype.val h; exact (by decide : (0 : Fin 4) ≠ 2) this⟩
  intro pre
  obtain ⟨u, hu⟩ := pre.exists_adj_of_nontrivial a
  have unique : ∀ v : Fin 4, (pathGraph 4).Adj 0 v → v = 1 := by decide +kernel
  exact u.2 (show u.val ∈ D from Finset.mem_singleton.mpr (unique u hu))

example : 0 < (pathGraph 4).algebraicConnectivity ∧ (pathGraph 4).algebraicConnectivity < 1 := by
  constructor
  · let G := pathGraph 4
    have eq : underlyingGraph (fun d : G.Dart => d.fst) (fun d => d.snd) = G := by
      ext u v; rw [underlyingGraph_adj]
      constructor
      · rintro ⟨_, d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [d.adj, d.adj.symm]
      · intro h; exact ⟨h.ne, ⟨(u,v),h⟩, Or.inl ⟨rfl,rfl⟩⟩
    change 0 < G.algebraicConnectivity
    apply (EndpointMapMultigraph.algebraicConnectivity_pos_iff _ _ (w := fun _ : G.Dart => 1 / 2)
      (fun _ => by norm_num) (fun d => d.adj.ne) (by decide)).mpr
    rw [eq]; exact connected_pathGraph_add_one 3
  · simpa only [D, card_singleton, Nat.cast_one] using
      (pathGraph 4).algebraicConnectivity_lt_card_separator_of_nonadjacent D cut
        (v := 3) (s := 1) (by decide) (by decide) (by decide)

-- K₂,₅: choosing the larger independent shore gives the upper bound two, rather than five.
open Classical in
example : (completeBipartiteGraph (Fin 2) (Fin 5)).algebraicConnectivity ≤ 2 := by
  let S := (univ : Finset (Fin 5)).map (Function.Embedding.inr : _ ↪ Fin 2 ⊕ _)
  have ind : (completeBipartiteGraph (Fin 2) (Fin 5)).IsIndepSet (S : Set _) := by
    intro x hx y hy _
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    change ¬ ((false = true ∧ true = true) ∨ (true = true ∧ false = true))
    decide
  have result := IsIndepSet.algebraicConnectivity_le_compl_card _ ind (by simp [S])
  simpa [S] using result

-- The empty residual is not a separator: the bound requires surviving vertices in two
-- different components. The strict spectral certificate, when available, gives the full
-- MathlibExt deletion predicate, not just a lower bound on minimum degree.
example (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (h : 2 < G.algebraicConnectivity) :
    G.IsVertexConnected 3 := G.isVertexConnected_of_lt_algebraicConnectivity (by decide) (by
      norm_num; exact h)

example (G : SimpleGraph (Fin 4)) :
    (G.induce ((univ : Finset (Fin 4)) : Set (Fin 4))ᶜ).Preconnected := by
  intro v; exact False.elim (v.2 (mem_univ _))
