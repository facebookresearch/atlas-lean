/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LevelOneDisplayHypercubes
import DomainsTest.Biology.Phylogenetics.TreeOfBlobs

open Domains.Biology.Phylogenetics.TreeOfBlobs

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

-- With no reticulation there is a unique switching; its range consists of just one topology.
example (h : IsEmpty N.Reticulation) : (Set.range N.displayedClusters).ncard = 1 := by
  let _ := h
  simpa using (N.maximum_displayedClusters_iff.mpr (fun _ _ _ => Subsingleton.elim _ _))

-- Unlabelled dead ends do not give a spurious empty cluster.
example (s : N.Switching) : ∅ ∉ N.displayedClusters s := fun h => Set.not_nonempty_empty h.1

open DomainsTest.Biology.Phylogenetics.TreeOfBlobs

private abbrev tri := hybridChildNetwork

private def hybrid : tri.Reticulation :=
  ⟨2, by rw [Nat.card_eq_fintype_card]; decide⟩

private lemma hybrid_unique (j : tri.Reticulation) : j = hybrid := by
  have h : ∀ v : Fin 5, Fintype.card {e // tri.tgt e = v} = 2 → v = 2 := by decide
  have hj := j.2
  rw [Nat.card_eq_fintype_card] at hj
  exact Subtype.ext (h j.1 hj)

private def direct (j : tri.Reticulation) : {e // tri.tgt e = j.1} :=
  ⟨1, by rw [hybrid_unique j]; rfl⟩

private def indirect (j : tri.Reticulation) : {e // tri.tgt e = j.1} :=
  ⟨2, by rw [hybrid_unique j]; rfl⟩

-- The two switchings of the triangle really do make different edge choices.
example : direct hybrid ≠ indirect hybrid := by
  intro h
  exact (by decide : (1 : Fin 5) ≠ 2) (congrArg Subtype.val h)

-- But suppressing the resulting unary vertices gives the same labelled tree.
example : tri.displayedClusters direct = tri.displayedClusters indirect := by
  apply tri.displayedClusters_eq_of_triangle hybrid (p := 0) (q := 1)
  · exact fun j hj => (hj (hybrid_unique j)).elim
  · refine ⟨0, rfl, rfl, fun h => ?_⟩
    rw [Nat.card_eq_fintype_card] at h
    exact ((by decide : Fintype.card {e // tri.tgt e = 1} ≠ 2) h).elim
  · exact ⟨1, rfl, rfl, fun _ => rfl⟩
  · exact ⟨2, rfl, rfl, fun _ => rfl⟩
