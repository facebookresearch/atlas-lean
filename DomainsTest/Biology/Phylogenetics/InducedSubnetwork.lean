/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InducedSubnetwork

@[expose] public section

open Phylogenetics.InducedSubnetwork

private def viaMiddle : Route := ⟨4, {1, 2}, by decide, by decide⟩
private def shortcut : Route := ⟨4, {1}, by decide, by decide⟩

example : viaMiddle.Arc 1 2 ∧ ¬ viaMiddle.Arc 1 4 := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    omega
  · intro h
    exact h.2.2.2 2 (by decide) (by decide) (by decide)

example : select {viaMiddle, shortcut} {4} = {viaMiddle, shortcut} := by decide

private def toFive : Route := ⟨5, {1, 2}, by decide, by decide⟩
private def toSix : Route := ⟨6, ∅, by decide, by decide⟩
private def oneEdge : Route := ⟨4, ∅, by decide, by decide⟩
private def viaTwo : Route := ⟨4, {2}, by decide, by decide⟩

-- A network with a reticulate leaf 4, and two ordinary leaves 5 and 6.
private def sample : Finset Route := {viaMiddle, shortcut, toFive, toSix}

private theorem sample_network : NetworkOn sample {4, 5, 6} := by
  constructor
  · constructor
    · decide
    · have splice : ∀ p ∈ sample, ∀ q ∈ sample, ∀ v ∈ p.inside, v ∈ q.inside →
          ∃ r ∈ sample, r.tip = q.tip ∧
            r.inside = p.inside.filter (· ≤ v) ∪ q.inside.filter (v < ·) := by decide
      intro p hp q hq v hv hw
      obtain ⟨r, hr, ht, hm⟩ := splice p hp q hq v hv hw
      exact ⟨r, hr, ht, by simp [hm]⟩
  · decide
  · decide
  · have branching : ∀ p ∈ sample, ∀ v ∈ p.inside, ∀ a ∈ p.vertices, ∀ b ∈ p.vertices,
        ¬ ∀ q ∈ sample, v ∈ q.inside → q.Arc a v ∧ q.Arc v b := by unfold Route.Arc; decide
    intro p hp v hv
    rintro ⟨a, b, hab⟩
    exact branching p hp v hv a (hab p hp hv).1.1 b (hab p hp hv).2.2.1 hab
  · rintro ⟨v, ⟨p, hp, hv⟩, h⟩
    have h₁ := (h toSix (by decide)).2.1
    have h₂ : ∀ s ∈ sample, 0 ∉ s.inside ∧ 6 ∉ s.inside := by decide
    simp only [toSix, Route.vertices, Finset.mem_insert, Finset.notMem_empty, or_false] at h₁
    rcases h₁ with rfl | rfl
    · exact (h₂ p hp).1 hv
    · exact (h₂ p hp).2 hv

example : IsTrinet (restrict sample {4, 5, 6}) :=
  sample_network.isTrinet_restrict (by decide) (by decide)

private theorem singleton_lsa : lowestStableAncestor sample {4} = 1 := by
  have hs : shortcut ∈ select sample {4} := by decide
  apply (lowestStableAncestor_eq_iff _ _ _ ⟨_, hs⟩).2
  refine ⟨Or.inr (by decide), fun w hw => ?_⟩
  have he := hw shortcut hs
  simpa [shortcut] using (show w ≤ 1 from (Finset.mem_singleton.mp he).le)

private theorem selected_paths : belowLSA sample {4} = {viaTwo, oneEdge} := by
  ext q
  rw [mem_belowLSA, singleton_lsa]
  simp only [sample, Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or,
    exists_eq_left]
  have h₁ : ({1, 2} : Finset ℕ).filter (1 < ·) = {2} := by decide
  have h₂ : ({1} : Finset ℕ).filter (1 < ·) = ∅ := by decide
  simp [viaMiddle, shortcut, toFive, toSix, viaTwo, oneEdge, Route.ext_iff, h₁, h₂]

-- The longest path reduces to the direct arc already present. The result has one arc,
-- rather than two parallel arcs or an isolated taxon.
example : restrict sample {4} = {oneEdge} := by
  apply restrict_eq_iff.mpr
  rw [selected_paths]
  constructor
  · apply Relation.ReflTransGen.single
    refine ⟨2, ⟨viaTwo, by decide, by decide⟩, by decide, ⟨0, 4, ?_⟩, ?_⟩
    · unfold Route.Arc; decide
    · intro q
      simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left]
      simp [viaTwo, oneEdge, Route.ext_iff]
  · rintro H ⟨v, ⟨p, hp, hv⟩, -⟩
    obtain rfl := Finset.mem_singleton.mp hp
    exact Finset.notMem_empty v hv

example : restrict (restrict sample {4, 5}) {4} = restrict sample {4} :=
  restrict_restrict _ (by decide)
