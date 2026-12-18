/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CoverNerve.Refinement
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! # Tests for refinement maps on cover nerves -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology.CoverNerve TopologicalSpace

-- The four singletons of a square refine the cover by two rows and two columns. Choosing
-- the containing row or the containing column really gives different face maps.
example (G : AddCommGrpCat.{0}) (n : ℕ) :
    let U : Bool ⊕ Bool → Set (Bool × Bool) := Sum.elim
      (fun i => {p : Bool × Bool | p.1 = i}) (fun j => {p : Bool × Bool | p.2 = j})
    let V : Bool × Bool → Set (Bool × Bool) := fun p => {p}
    let r : Bool × Bool → Bool ⊕ Bool := fun p => .inl p.1
    let s : Bool × Bool → Bool ⊕ Bool := fun p => .inr p.2
    ∃ (hr : ∀ p, V p ⊆ U (r p)) (hs : ∀ p, V p ⊆ U (s p)),
      faceMap r hr ≠ faceMap s hs ∧
        AlgebraicTopology.CoverNerve.pullback r hr G n =
          AlgebraicTopology.CoverNerve.pullback s hs G n := by
  intro U V r s
  have hr (p) : V p ⊆ U (r p) := Set.singleton_subset_iff.mpr rfl
  have hs (p) : V p ⊆ U (s p) := Set.singleton_subset_iff.mpr rfl
  refine ⟨hr, hs, ?_, pullback_eq r s hr hs G n⟩
  let p := (false, true)
  let t : Faces V := ⟨{p}, Finset.singleton_nonempty _, p, by simp [V]⟩
  intro h
  have e := congrArg (fun f : Faces V →o Faces U => (f t).val) h
  change Finset.image r {p} = Finset.image s {p} at e
  simp [r, s] at e

-- Over infinite discrete ℕ the singleton cover refines every open cover. Its stage already
-- maps isomorphically to the direct limit: this tests the direction of the indexing arrows.
example (G : AddCommGrpCat.{0}) (n : ℕ) :
    ∃ U : Cover ℕ, U.members = Set.range (fun k : ℕ => (⟨{k}, isOpen_discrete _⟩ : Opens ℕ)) ∧
      IsIso (colimit.ι (system ℕ G n) U) := by
  let pt (k : ℕ) : Opens ℕ := ⟨{k}, isOpen_discrete _⟩
  let U : Cover ℕ := ⟨Set.range pt, top_le_iff.mp (fun k _ => Opens.mem_iSup.mpr
    ⟨⟨pt k, ⟨k, rfl⟩⟩, Set.mem_singleton k⟩)⟩
  refine ⟨U, rfl, isIso_ι_of_isTerminal (IsTerminal.ofUniqueHom (fun W => homOfLE ?_)
    (fun _ _ => Subsingleton.elim ..)) _⟩
  rintro ⟨_, k, rfl⟩
  obtain ⟨i, hi⟩ := W.covers.exists_mem k
  exact ⟨i, Set.singleton_subset_iff.mpr hi⟩
