/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LaterDivergenceTimeGraphs

/-! # Tests of the later-divergence-time graph characterization -/

open Phylogenetics.LaterDivergence
open Cslib.Bioinformatics.Phylogenetics.Splits

-- The leaves at the ends of the three-vertex path form the ingroup, not an edge.
example : (⟨0, 2, 1⟩ : Triplet (Fin 3)) ∈ colorTriples (SimpleGraph.pathGraph 3) id := by
  refine ⟨0, 2, 1, rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [SimpleGraph.pathGraph_adj]

-- With one species, even the smallest nonempty edge set is forbidden.
example : ¬ IsLDT (SimpleGraph.pathGraph 2) (fun _ => ()) := by
  intro h
  exact ((isLDT_iff _ _).1 h).1 0 1 (by simp [SimpleGraph.pathGraph_adj]) rfl

-- The same two-vertex path with distinct colors is realizable by the converse.
example : IsLDT (SimpleGraph.pathGraph 2) id := by
  apply (isLDT_iff _ _).2
  refine ⟨fun _ _ e => e.ne, ?_, ?_⟩
  · rintro ⟨e⟩
    have h := Fintype.card_le_of_injective e e.injective
    simp at h
  · have ne := (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
    refine ⟨_, isHierarchy_completion ne (F := ∅) (by simp) (by simp), ?_⟩
    rintro _ ⟨x, y, z, _, hxy, hxz, hyz, _⟩
    simp only [id_eq] at hxy hxz hyz
    omega

-- Two incompatible color triples rule out an explanation, even when neither alone does.
example {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} {σ : V → M} {a b c : M}
    (hab : (⟨a, b, c⟩ : Triplet M) ∈ colorTriples G σ)
    (hac : (⟨a, c, b⟩ : Triplet M) ∈ colorTriples G σ) : ¬ IsLDT G σ := by
  rintro ⟨T, S, h⟩
  obtain ⟨A, hA, ha, hb, hc⟩ := h.displays.1 _ hab
  obtain ⟨B, hB, ha', hc', hb'⟩ := h.displays.1 _ hac
  rcases S.hierarchy.2.2.2 _ hA _ hB with sub | sub | dis
  · exact hb' (sub hb)
  · exact hc (sub hc')
  · exact Finset.disjoint_left.mp dis ha ha'

-- Distinct colors do not remedy an induced four-vertex path.
example : ¬ IsLDT (SimpleGraph.pathGraph 4) id := by
  intro h
  exact ((isLDT_iff _ _).1 h).2.1 (.refl _)

-- An edgeless single-gene graph is realizable even with an unused species.
example : IsLDT (⊥ : SimpleGraph Unit) (fun _ => false) := by
  apply (isLDT_iff _ _).2
  refine ⟨fun _ _ h => h.elim, ?_, ?_⟩
  · rintro ⟨e⟩
    have h : (⊥ : SimpleGraph Unit).Adj (e 0) (e 1) :=
      e.map_rel_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
    exact h.elim
  · refine ⟨_, isHierarchy_completion (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty)
        (F := ∅) (by simp) (by simp), ?_⟩
    rintro _ ⟨_, _, _, _, _, _, _, h, _⟩
    exact h.elim
