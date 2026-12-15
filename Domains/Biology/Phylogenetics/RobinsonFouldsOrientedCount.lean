/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Counting splits oriented away from an anchor

A split has two sides. An anchor labels one taxon, so exactly one side does
not contain it. Counting these sides once agrees with the ordinary RF
normalization by dividing the symmetric difference of the two-sided sets by two.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open scoped symmDiff

private theorem side_mem_compl_image {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset (Finset X)) (s : Finset X) : s ∈ A.image (·ᶜ) ↔ sᶜ ∈ A := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    simpa only [compl_compl] using ht
  · intro h
    exact Finset.mem_image.mpr ⟨sᶜ, h, compl_compl s⟩

private theorem oriented_mem_union {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset (Finset X)) (z : X) (hA : ∀ s ∈ A, z ∉ s) (s : Finset X) :
    s ∈ A ∪ A.image (·ᶜ) ↔ (z ∉ s ∧ s ∈ A) ∨ (z ∈ s ∧ sᶜ ∈ A) := by
  rw [Finset.mem_union, side_mem_compl_image]
  constructor
  · rintro (ha | hc)
    · exact Or.inl ⟨hA _ ha, ha⟩
    · exact Or.inr ⟨by simpa only [Finset.mem_compl, not_not] using hA _ hc, hc⟩
  · rintro (⟨_, ha⟩ | ⟨_, hc⟩)
    · exact Or.inl ha
    · exact Or.inr hc

/-- **Counting both sides doubles the oriented split disagreement.**
The doubled side sets have twice as many disagreements as the anchor-oriented side sets.
The proof is derived here from complement involution.

Source: derived here. -/
theorem oriented_symmDiff_card {X : Type*} [Fintype X] [DecidableEq X]
    (A B : Finset (Finset X)) (z : X) (hA : ∀ s ∈ A, z ∉ s) (hB : ∀ s ∈ B, z ∉ s) :
    ((A ∪ A.image (·ᶜ)) ∆ (B ∪ B.image (·ᶜ))).card = 2 * (A ∆ B).card := by
  classical
  let C := A ∆ B
  have hC (s : Finset X) (hs : s ∈ C) : z ∉ s := by
    exact (Finset.mem_symmDiff.mp hs).elim (fun h => hA s h.1) (fun h => hB s h.1)
  have he : (A ∪ A.image (·ᶜ)) ∆ (B ∪ B.image (·ᶜ)) = C ∪ C.image (·ᶜ) := by
    ext s
    rw [Finset.mem_symmDiff, oriented_mem_union A z hA, oriented_mem_union B z hB,
      oriented_mem_union C z hC]
    by_cases hz : z ∈ s <;> simp [hz, C, Finset.mem_symmDiff]
  have hd : Disjoint C (C.image (·ᶜ)) := by
    refine Finset.disjoint_left.mpr fun s hs hc => ?_
    have hns : z ∉ sᶜ := hC sᶜ ((side_mem_compl_image C s).mp hc)
    exact (hC s hs) (by simpa only [Finset.mem_compl, not_not] using hns)
  have hc : (C.image (·ᶜ)).card = C.card :=
    Finset.card_image_of_injective _ compl_injective
  rw [he, Finset.card_union_of_disjoint hd, hc]
  change C.card + C.card = 2 * C.card
  omega

/-- **Equal-sized split sets have twice the one-sided disagreement.**
For equally sized oriented split sets, the symmetric difference counts twice the
number of missing source splits. The proof is derived here by subtracting their intersection.

Source: derived here. -/
theorem symmDiff_card_eq_two_missing {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : A.card = B.card) : (A ∆ B).card = 2 * (A \ B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · omega
  · refine Finset.disjoint_left.mpr fun s hs ht => ?_
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).1

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
