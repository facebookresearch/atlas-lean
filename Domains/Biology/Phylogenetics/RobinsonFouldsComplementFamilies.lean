/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsOrientedCount
public import Domains.Biology.Phylogenetics.RobinsonFouldsRelabel

/-!
# Common sides and complements in RF counting

Changing taxon names commutes with taking the other orientation of a split.
A family of sides shared by both trees cancels from the symmetric difference
when it is disjoint from the sides being compared.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open scoped symmDiff

/-- **Relabeling commutes with complementation.** The relabeling is a bijection on all taxa.

Source: derived here. -/
theorem relabelSides_compl {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (S : Finset X) : relabelSides e Sᶜ = (relabelSides e S)ᶜ := by
  ext y
  change y ∈ (Sᶜ).map e.toEmbedding ↔ y ∈ (S.map e.toEmbedding)ᶜ
  simp only [Finset.mem_map, Finset.mem_compl]
  have h (s : Finset X) : (∃ x ∈ s, e.toEmbedding x = y) ↔ e.symm y ∈ s := by
    constructor
    · rintro ⟨x, hx, he⟩
      change e x = y at he
      have hx' : x = e.symm y := (e.symm_apply_apply x).symm.trans (congrArg e.symm he)
      exact hx' ▸ hx
    · intro hx
      exact ⟨e.symm y, hx, e.apply_symm_apply y⟩
  constructor
  · rintro ⟨x, hx, he⟩ ht
    have ht' := (h S).mp ht
    change e x = y at he
    have hx' : x = e.symm y := (e.symm_apply_apply x).symm.trans (congrArg e.symm he)
    exact hx (hx'.symm ▸ ht')
  · intro hx
    exact ⟨e.symm y, fun hS => hx ((h S).mpr hS), e.apply_symm_apply y⟩

/-- **Include both sides of the displayed splits.** This does not assume the displayed
family uses any particular orientation.

Source: derived here. -/
noncomputable def withComplementSides {X : Type} [Fintype X] [DecidableEq X]
    (A : Finset (Finset X)) : Finset (Finset X) := by
  classical
  exact A ∪ A.image (·ᶜ)

/-- **Adding a side whose complement already occurs does not affect the two-sided set.**

Source: derived here. -/
theorem withComplementSides_insert_compl {X : Type} [Fintype X] [DecidableEq X]
    {A : Finset (Finset X)} {s : Finset X} (hs : s ∈ A) :
    ∀ [DecidableEq (Finset X)], withComplementSides (insert sᶜ A) = withComplementSides A := by
  classical
  intro inst
  ext t
  simp only [withComplementSides, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ((rfl | ht) | ⟨u, rfl | hu, rfl⟩)
    · exact Or.inr ⟨s, hs, rfl⟩
    · exact Or.inl ht
    · exact Or.inl (by simpa only [compl_compl] using hs)
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (ht | ⟨u, hu, rfl⟩)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ⟨u, Or.inr hu, rfl⟩

/-- **Relabel the two-sided family.** Taking both orientations commutes with a taxon bijection.

Source: derived here. -/
theorem withComplementSides_relabel {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (A : Finset (Finset X)) :
    (withComplementSides A).map (relabelSides e) =
      withComplementSides (A.map (relabelSides e)) := by
  classical
  unfold withComplementSides
  rw [Finset.map_union]
  have h : (A.image (·ᶜ)).map (relabelSides e) =
      (A.map (relabelSides e)).image (·ᶜ) := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro s _
    exact relabelSides_compl e s
  rw [h]

/-- **Cancel shared sides in the symmetric difference.** The common family is disjoint
from the two nontrivial side sets.

Source: derived here. -/
theorem symmDiff_union_cancel {α : Type*} [DecidableEq α] (T A B : Finset α)
    (hA : Disjoint T A) (hB : Disjoint T B) : (T ∪ A) ∆ (T ∪ B) = A ∆ B := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  by_cases hx : x ∈ T
  · have hxa := Finset.disjoint_left.mp hA hx
    have hxb := Finset.disjoint_left.mp hB hx
    simp [hx, hxa, hxb]
  · simp [hx]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
