/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionModels

/-!
# Coefficient transport of original supplied projective models

A native additive homology-preserving functor that preserves projectives
maps the original models to native projective resolutions. Their native
homotopy comparison with a supplied target family gives a natural
comparison of the existing model functors. Every mapped augmentation is
retained; no target-model isomorphism is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]

/-- The native quotient factors retain the actual mapped original chain map. -/
theorem mapHomotopyCategory_resolutionMap {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    (F.mapHomotopyCategory (.down ℕ)).map ((HomotopyCategory.quotient C _).map f) =
      (HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex (.down ℕ)).map f) := by
  simpa only [Functor.comp_map, Functor.mapHomotopyCategoryFactors_hom_app,
    Category.id_comp, Category.comp_id] using
      (F.mapHomotopyCategoryFactors (.down ℕ)).hom.naturality f

/-- Native comparison of the actually mapped original resolution with the supplied target model. -/
def suppliedCoefficientComparison (P : ∀ X : C, ProjectiveResolution X)
    (Q : ∀ Y : D, ProjectiveResolution Y) :
    suppliedModels P ⋙ F.mapHomotopyCategory (.down ℕ) ≅ F ⋙ suppliedModels Q :=
  NatIso.ofComponents (fun X => HomotopyCategory.isoOfHomotopyEquiv
    (homotopyEquiv (F.mapProjectiveResolution (P X)) (Q (F.obj X)))) (by
    intro X Y f
    let η := F.mapProjectiveResolutionHom (liftHom f (P X) (P Y))
    let θ₁ := Hom.cast (Hom.comp η
      (liftHom (𝟙 (F.obj Y)) (F.mapProjectiveResolution (P Y)) (Q (F.obj Y))))
      (Category.comp_id (F.map f))
    let θ₂ := Hom.cast (Hom.comp
      (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X)))
      (liftHom (F.map f) (Q (F.obj X)) (Q (F.obj Y)))) (Category.id_comp (F.map f))
    have h := HomotopyCategory.eq_of_homotopy θ₁.hom θ₂.hom
      (liftHomotopy (F.map f) θ₁.hom θ₂.hom θ₁.hom_comp_π θ₂.hom_comp_π)
    change (F.mapHomotopyCategory (.down ℕ)).map
        ((HomotopyCategory.quotient C _).map (lift f (P X) (P Y))) ≫
          (HomotopyCategory.quotient D _).map
            (lift (𝟙 (F.obj Y)) (F.mapProjectiveResolution (P Y)) (Q (F.obj Y))) =
      (HomotopyCategory.quotient D _).map
        (lift (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))) ≫
          (HomotopyCategory.quotient D _).map
            (lift (F.map f) (Q (F.obj X)) (Q (F.obj Y)))
    rw [mapHomotopyCategory_resolutionMap]
    simpa only [θ₁, θ₂, η, Hom.cast_hom, Hom.comp_hom,
      Functor.mapProjectiveResolutionHom_hom, liftHom_hom, Functor.map_comp] using h)

/-- The actual native mapped augmentation is the readout of the coefficient comparison. -/
theorem suppliedCoefficientComparison_augmentation
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y) (X : C) :
    (suppliedCoefficientComparison F P Q).hom.app X ≫
        (HomotopyCategory.quotient D _).map (Q (F.obj X)).π =
      (HomotopyCategory.quotient D _).map (F.mapProjectiveResolution (P X)).π := by
  change (HomotopyCategory.quotient D _).map
      (homotopyEquiv (F.mapProjectiveResolution (P X)) (Q (F.obj X))).hom ≫
        (HomotopyCategory.quotient D _).map (Q (F.obj X)).π = _
  rw [← (HomotopyCategory.quotient D _).map_comp, homotopyEquiv_hom_π]

/-- The coefficient comparison uses the actual original mapped lift of every source morphism. -/
theorem suppliedCoefficientComparison_original_map
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    {X Y : C} (f : X ⟶ Y) :
    (HomotopyCategory.quotient D _).map
        (F.mapProjectiveResolutionHom (liftHom f (P X) (P Y))).hom ≫
          (suppliedCoefficientComparison F P Q).hom.app Y =
      (suppliedCoefficientComparison F P Q).hom.app X ≫
        (HomotopyCategory.quotient D _).map
          (liftHom (F.map f) (Q (F.obj X)) (Q (F.obj Y))).hom := by
  have h := (suppliedCoefficientComparison F P Q).hom.naturality f
  simpa only [Functor.comp_map, suppliedModels, mapHomotopyCategory_resolutionMap,
    Functor.mapProjectiveResolutionHom_hom, liftHom_hom] using h

end CategoryTheory.ProjectiveResolution
