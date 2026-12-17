/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Filtration.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Exhaustion of an integer-indexed filtration with a full zero step

For a native filtration indexed by opposite integers, the monic structure
maps and an isomorphism at index zero give the original underlying object
as its colimit. The proof compares each index to zero; it does not assume
colimit preservation, completeness or a finite upper bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Filtration

variable {C : Type u} [Category.{v} C] {H : C} (F : Filtration H ℤᵒᵖ)
    [IsIso (F.ι.app (op 0))]

/-- The native filtration structure maps form its original cocone. -/
def fullStepCocone : Cocone F.diagram where
  pt := H
  ι := F.ι

/-- Every level at or below the full step has its actual structure map as an isomorphism. -/
def fullStepLowerIso (i : ℤᵒᵖ) (hi : i.unop ≤ 0) : F.obj i ≅ H := by
  let f : op 0 ⟶ i := (homOfLE hi).op
  have hF : F.diagram.map f ≫ F.ι.app i = F.ι.app (op 0) := by
    simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
  refine
    { hom := F.ι.app i
      inv := inv (F.ι.app (op 0)) ≫ F.diagram.map f
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (F.ι.app i)).1
    simp only [Category.assoc, hF, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · simp only [Category.assoc, hF, IsIso.inv_hom_id]

/-- A full zero step earns exhaustion by the actual native colimit universal property. -/
def fullStepCoconeIsColimit : IsColimit (fullStepCocone F) where
  desc s := inv (F.ι.app (op 0)) ≫ s.ι.app (op 0)
  fac s i := by
    by_cases hi : 0 ≤ i.unop
    · let f : i ⟶ op 0 := (homOfLE hi).op
      have hF : F.diagram.map f ≫ F.ι.app (op 0) = F.ι.app i := by
        simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
      calc
        _ = (F.diagram.map f ≫ F.ι.app (op 0)) ≫
            inv (F.ι.app (op 0)) ≫ s.ι.app (op 0) := by
          rw [hF]
        _ = F.diagram.map f ≫ s.ι.app (op 0) := by
          simp only [Category.assoc, IsIso.hom_inv_id_assoc]
        _ = s.ι.app i := s.w f
    · let f : op 0 ⟶ i := (homOfLE (show i.unop ≤ 0 by omega)).op
      have hF : F.diagram.map f ≫ F.ι.app i = F.ι.app (op 0) := by
        simpa only [Functor.const_map, Category.comp_id] using F.ι.naturality f
      have hs : F.diagram.map f ≫ s.ι.app i = s.ι.app (op 0) := s.w f
      have hret : F.ι.app i ≫ inv (F.ι.app (op 0)) ≫ F.diagram.map f =
          𝟙 (F.obj i) := by
        apply (cancel_mono (F.ι.app i)).1
        simp only [Category.assoc, hF, IsIso.inv_hom_id, Category.comp_id,
          Category.id_comp]
      calc
        _ = F.ι.app i ≫ inv (F.ι.app (op 0)) ≫ F.diagram.map f ≫ s.ι.app i := by
          rw [hs]
        _ = (F.ι.app i ≫ inv (F.ι.app (op 0)) ≫ F.diagram.map f) ≫ s.ι.app i := by
          simp only [Category.assoc]
        _ = s.ι.app i := by rw [hret, Category.id_comp]
  uniq s m hm := by
    apply (cancel_epi (F.ι.app (op 0))).1
    change F.ι.app (op 0) ≫ m =
      F.ι.app (op 0) ≫ inv (F.ι.app (op 0)) ≫ s.ι.app (op 0)
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact hm (op 0)

end CategoryTheory.Filtration
