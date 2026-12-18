/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorImageAugmentations

/-!
# The native exact-functor image of a supplied mixed Ext class

The existing native Ext.mapExactFunctor has the original two-augmentation
roof in the image complexes F(P) and F(I). Exactness makes their actual
augmentations quasi-isomorphisms; their terms are not assumed projective
or injective. The native derived factorization and mapped cohomology
reader cancel the original source and terminal augmentations.

Source/target Ext and derived-category universes remain independent.
No new Ext map or resolution factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

private theorem shifted_map_pre_post
    {C : Type*} [Category* C] [HasShift C ℤ]
    {D : Type*} [Category* D] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {X X' Y Y' : C} {n : ℤ}
    (r : X' ⟶ X) (x : ShiftedHom X Y n) (s : Y ⟶ Y') :
    (r ≫ x ≫ s⟦n⟧').map G = G.map r ≫ x.map G ≫ (G.map s)⟦n⟧' := by
  rw [← Category.assoc, ← ShiftedHom.mk₀_comp 0 rfl r x,
    ← ShiftedHom.comp_mk₀ ((ShiftedHom.mk₀ 0 rfl r).comp x (add_zero n)) 0 rfl s,
    ShiftedHom.map_comp, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  simp only [Category.assoc]

namespace CategoryTheory.Functor

universe u v u' v' w w' t t'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)

/-- Native Ext transport reads the original functor-image class with its two augmentations. -/
theorem mapExactFunctor_mixedExtClass_hom
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ((ProjectiveResolution.mixedExtClass P I n z).mapExactFunctor F).hom =
      inv (DerivedCategory.Q.map (F.imageProjectiveAugmentation P)) ≫
        (CohomologyClass.mapAdditiveFunctor F P.cochainComplex I.cochainComplex
          (n : ℤ) z).toShiftedHom ≫
            (inv (DerivedCategory.Q.map (F.imageInjectiveAugmentation I)))⟦(n : ℤ)⟧' := by
  rw [← cancel_epi (DerivedCategory.Q.map (F.imageProjectiveAugmentation P)),
    ← cancel_mono ((DerivedCategory.Q.map (F.imageInjectiveAugmentation I))⟦(n : ℤ)⟧')]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id, Category.comp_id]
  rw [Ext.mapExactFunctor_hom, imageProjectiveAugmentation_map,
    imageInjectiveAugmentation_map, ProjectiveResolution.mixedExtClass_hom,
    shifted_map_pre_post, CohomologyClass.toShiftedHom_mapAdditiveFunctor]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app, Iso.inv_hom_id_app, IsIso.hom_inv_id, IsIso.inv_hom_id,
    Functor.map_id, Category.comp_id, Category.id_comp]

end CategoryTheory.Functor
