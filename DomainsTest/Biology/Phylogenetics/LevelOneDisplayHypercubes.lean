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

private abbrev square := fourBlobNetwork
private abbrev node4 (i : Fin 9) : square.toGraph.vertexSet := ⟨i, trivial⟩

private def hybrid4 : square.Reticulation :=
  ⟨4, by rw [Nat.card_eq_fintype_card]; decide⟩

private def squareCycle : square.toGraph.toSimpleGraph.Walk (node4 1) (node4 1) := by
  have a : square.toGraph.toSimpleGraph.Adj (node4 1) (node4 2) :=
    ⟨by decide, ⟨2, Or.inl ⟨rfl, rfl⟩⟩⟩
  have b : square.toGraph.toSimpleGraph.Adj (node4 2) (node4 4) :=
    ⟨by decide, ⟨5, Or.inl ⟨rfl, rfl⟩⟩⟩
  have c : square.toGraph.toSimpleGraph.Adj (node4 3) (node4 4) :=
    ⟨by decide, ⟨6, Or.inl ⟨rfl, rfl⟩⟩⟩
  have d : square.toGraph.toSimpleGraph.Adj (node4 1) (node4 3) :=
    ⟨by decide, ⟨3, Or.inl ⟨rfl, rfl⟩⟩⟩
  exact .cons a (.cons b (.cons c.symm (.cons d.symm .nil)))

-- The cut-off is four, not five: the diamond reticulation has a four-edge underlying cycle.
example : square.IsNontrivialReticulation hybrid4 :=
  ⟨_, squareCycle, by rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]; decide,
    by decide, by decide⟩

private lemma onlyHybrid4 (j : square.Reticulation) : j = hybrid4 := by
  have h : ∀ v : Fin 9, Fintype.card {e // square.tgt e = v} = 2 → v = 4 := by decide
  have hj := j.2
  rw [Nat.card_eq_fintype_card] at hj
  exact Subtype.ext (h j.1 hj)

private def leftSide (j : square.Reticulation) : {e // square.tgt e = j.1} :=
  ⟨5, by rw [onlyHybrid4 j]; rfl⟩

private def rightSide (j : square.Reticulation) : {e // square.tgt e = j.1} :=
  ⟨6, by rw [onlyHybrid4 j]; rfl⟩

-- Changing the incoming arc really changes the displayed hierarchy, unlike the triangle test.
example : square.displayedClusters leftSide ≠ square.displayedClusters rightSide := by
  have tc : square.IsTreeChild := by
    unfold RootedBinaryNetwork.IsTreeChild
    simp only [Set.mem_range, RootedBinaryNetwork.toDigraph, Nat.card_eq_fintype_card]
    decide
  have ordered : ∀ e : Fin 9, square.src e < square.tgt e := by decide
  have mono {a b : Fin 9} (h : Relation.ReflTransGen square.toDigraph.Adj a b) : a ≤ b := by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact ih.trans (ordered e).le
  apply square.displayedClusters_ne_of_incomparable_parents tc leftSide rightSide hybrid4
  · change ¬ Relation.ReflTransGen square.toDigraph.Adj 2 3
    intro h
    rcases h.cases_tail with he | ⟨w, hw, ⟨e, he, ht⟩⟩
    · exact (by decide : (3 : Fin 9) ≠ 2) he
    · have parent : ∀ e : Fin 9, square.tgt e = 3 → square.src e = 1 := by decide
      have hle := mono hw
      rw [← he, parent e ht] at hle
      exact (by decide : ¬ (2 : Fin 9) ≤ 1) hle
  · exact fun h => (by decide : ¬ (3 : Fin 9) ≤ 2) (mono h)
