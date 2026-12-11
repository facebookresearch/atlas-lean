/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InducedSubnetwork
import Mathlib.Logic.Equiv.Basic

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

private inductive Taxon | A | B deriving DecidableEq

private def spoke (n : ℕ) (x : Taxon) : Route :=
  ⟨match x with | .A => n + 1 | .B => n + 2, ∅, by cases x <;> omega, by simp⟩

private def starPaths (n : ℕ) : Finset Route := {spoke n .A, spoke n .B}

private theorem spoke_mem (n : ℕ) (x : Taxon) : spoke n x ∈ starPaths n := by
  cases x <;> simp [starPaths]

private theorem mem_starPaths {n : ℕ} {p : Route} (hp : p ∈ starPaths n) : ∃ x, p = spoke n x := by
  rcases Finset.mem_insert.mp hp with h | h
  · exact ⟨.A, h⟩
  · exact ⟨.B, Finset.mem_singleton.mp h⟩

private noncomputable def star (n : ℕ) : LabelledNetwork Taxon where
  paths := starPaths n
  network := by
    have emptyInside {p} (hp : p ∈ starPaths n) : p.inside = ∅ := by
      obtain ⟨x, rfl⟩ := mem_starPaths hp; rfl
    refine ⟨⟨?_, ?_⟩, ⟨_, Finset.mem_image_of_mem Route.tip (spoke_mem n .A)⟩, rfl, ?_, ?_⟩
    · intro p _ q hq; simp [emptyInside hq]
    · intro p hp q hq v hv; simp [emptyInside hp] at hv
    · intro p hp v hv; simp [emptyInside hp] at hv
    · rintro ⟨v, ⟨p, hp, hv⟩, -⟩; simp [emptyInside hp] at hv
  label := Equiv.ofBijective
    (fun x => ⟨(spoke n x).tip, Finset.mem_image_of_mem Route.tip (spoke_mem n x)⟩) (by
      constructor
      · intro x y he
        have h : (spoke n x).tip = (spoke n y).tip := congrArg Subtype.val he
        cases x <;> cases y <;> simp_all [spoke]
      · intro v
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp v.property
        obtain ⟨x, rfl⟩ := mem_starPaths hp
        exact ⟨x, Subtype.ext he⟩)

-- The same names A and B occupy coordinates (1, 2) and (3, 4), respectively.
private def renumber : ℕ ≃ ℕ := (Equiv.swap 1 3).trans (Equiv.swap 2 4)

private theorem spoke_match (x : Taxon) : (spoke 0 x).Matches renumber (spoke 2 x) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · cases x <;> decide
  · intro v; simp [spoke]
  · cases x <;> decide

private noncomputable def starIso : LeafIsomorphism (star 0) (star 2) where
  vertex := renumber
  root := by decide
  leaves x := by cases x <;> decide
  forth p hp := by
    obtain ⟨x, rfl⟩ := mem_starPaths hp
    exact ⟨spoke 2 x, spoke_mem 2 x, spoke_match x⟩
  back q hq := by
    obtain ⟨x, rfl⟩ := mem_starPaths hq
    exact ⟨spoke 0 x, spoke_mem 0 x, spoke_match x⟩

example : NetworkEquivalent (star 0) (star 2) := starIso.networkEquivalent

example : (starIso.restrictTo {Taxon.A} (by decide)).vertex 1 = 3 :=
  (starIso.restrictTo {Taxon.A} (by decide)).leaves ⟨Taxon.A, by decide⟩

-- This permutation preserves the order of the two vertices on the path 0 → 2,
-- but it moves the root. It is therefore not even a match of this path with itself.
example : ¬ (spoke 0 .B).Matches (Equiv.swap 0 1) (spoke 0 .B) :=
  fun h => (by decide : (Equiv.swap 0 1) (0 : ℕ) ≠ 0) h.root
