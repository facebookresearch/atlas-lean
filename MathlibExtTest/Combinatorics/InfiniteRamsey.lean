/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfiniteRamsey

open MetaMathlibExt

-- Arity zero gives the color of the empty finset, without a separate inhabitance premise.
example {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite) (χ : Finset α → ι) :
    ∃ Y ⊆ X, Y.Infinite ∧ IsHomogeneousFor 0 χ Y (χ ∅) := by
  obtain ⟨Y, hYX, hY, c, hc⟩ := infinite_ramsey hX 0 χ
  have heq : χ ∅ = c := hc ∅ rfl (by simp)
  exact ⟨Y, hYX, hY, heq.symm ▸ hc⟩

-- A consumer of the standard homogeneity predicate can compare arbitrary triples.
example {α : Type*} {X : Set α} (hX : X.Infinite) (χ : Finset α → Bool) :
    ∃ Y ⊆ X, Y.Infinite ∧
      ∀ s t : Finset α, s.card = 3 → t.card = 3 → (↑s : Set α) ⊆ Y → (↑t : Set α) ⊆ Y →
        χ s = χ t := by
  obtain ⟨Y, hYX, hY, _, hc⟩ := infinite_ramsey hX 3 χ
  exact ⟨Y, hYX, hY, fun s t hsc htc hs ht ↦ (hc s hsc hs).trans (hc t htc ht).symm⟩

-- At the smallest positive arity, a coloring of points gives an infinite constant-color set.
example {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite) (f : α → ι) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧ ∃ c : ι, ∀ x ∈ Y, f x = c := by
  classical
  let χ (s : {s : Finset α // s.card = 1 ∧ (↑s : Set α) ⊆ X}) : ι :=
    f (Finset.card_eq_one.mp s.property.1).choose
  obtain ⟨Y, hYX, hY, c, hc⟩ := infinite_ramsey_subsets hX χ
  refine ⟨Y, hYX, hY, c, ?_⟩
  intro x hx
  let s : {s : Finset α // s.card = 1 ∧ (↑s : Set α) ⊆ X} :=
    ⟨{x}, Finset.card_singleton x, by simpa using hYX hx⟩
  have heq : (Finset.card_eq_one.mp s.property.1).choose = x := by
    simp [s]
  simpa [χ, heq] using hc s (by simpa [s] using hx)

-- A two-color consumer can compare arbitrary triples of an infinite subset of `X`.
example {α : Type*} {X : Set α} (hX : X.Infinite)
    (χ : {s : Finset α // s.card = 3 ∧ (↑s : Set α) ⊆ X} → Bool) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧
      ∀ s t, (↑s.1 : Set α) ⊆ Y → (↑t.1 : Set α) ⊆ Y → χ s = χ t := by
  obtain ⟨Y, hYX, hY, _, hc⟩ := infinite_ramsey_subsets hX χ
  exact ⟨Y, hYX, hY, fun s t hs ht ↦ (hc s hs).trans (hc t ht).symm⟩

-- The palette can have just one color at every arity.
example {α : Type*} {X : Set α} (hX : X.Infinite) {k : ℕ}
    (χ : {s : Finset α // s.card = k ∧ (↑s : Set α) ⊆ X} → Fin 1) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧ ∀ s, (↑s.1 : Set α) ⊆ Y → χ s = 0 := by
  obtain ⟨Y, hYX, hY, c, hc⟩ := infinite_ramsey_subsets hX χ
  exact ⟨Y, hYX, hY, fun s hs ↦ (hc s hs).trans (Subsingleton.elim c 0)⟩

-- The subtype formulation at arity zero recovers the color of its empty subset.
example {α ι : Type*} [Finite ι] {X : Set α} (hX : X.Infinite)
    (χ : {s : Finset α // s.card = 0 ∧ (↑s : Set α) ⊆ X} → ι) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧
      ∀ s, (↑s.1 : Set α) ⊆ Y → χ s = χ ⟨∅, by simp⟩ := by
  obtain ⟨Y, hYX, hY, _, hc⟩ := infinite_ramsey_subsets hX χ
  let e : {s : Finset α // s.card = 0 ∧ (↑s : Set α) ⊆ X} := ⟨∅, by simp⟩
  have he := hc e (by simp [e])
  exact ⟨Y, hYX, hY, fun s hs ↦ (hc s hs).trans he.symm⟩
