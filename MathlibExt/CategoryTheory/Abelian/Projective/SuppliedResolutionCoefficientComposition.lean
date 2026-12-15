/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorComposition
public import MathlibExt.Algebra.Homology.HomotopyCategory.MapFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Composition of actual supplied-resolution coefficient comparisons

Successive coefficient transport uses the actual mapped original
resolution, its original native comparison with the supplied intermediate
family, and the actual comparison with the supplied final family. Native
complex-composition coherence and augmented lift homotopies prove that
this path equals direct composite transport. The whole functor square
uses the existing native associators and retains all original maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]

/-- Actual augmented native maps prove the pointwise coefficient-composition square. -/
theorem suppliedCoefficientComparison_comp_app
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (S : ∀ Z : E, ProjectiveResolution Z) (X : C) :
    (G.mapHomotopyCategory (.down ℕ)).map ((suppliedCoefficientComparison F P Q).hom.app X) ≫
        (suppliedCoefficientComparison G Q S).hom.app (F.obj X) =
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.down ℕ)).hom.app
          ((suppliedModels P).obj X) ≫
        (suppliedCoefficientComparison (F ⋙ G) P S).hom.app X := by
  rw [suppliedCoefficientComparison_hom_app, mapHomotopyCategory_resolutionMap,
    suppliedCoefficientComparison_hom_app,
    Functor.mapHomotopyCategoryCompIso_original_hom, suppliedCoefficientComparison_hom_app,
    ← (HomotopyCategory.quotient E _).map_comp,
    ← (HomotopyCategory.quotient E _).map_comp]
  let η := Hom.cast
    (G.mapProjectiveResolutionHom
      (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))))
    (G.map_id (F.obj X))
  let φ := Hom.cast (Hom.comp η
    (liftHom (𝟙 (G.obj (F.obj X))) (G.mapProjectiveResolution (Q (F.obj X)))
      (S (G.obj (F.obj X))))) (Category.id_comp (𝟙 (G.obj (F.obj X))))
  let ψ := Hom.cast
    (Hom.comp (F.mapProjectiveResolutionCompHom G (P X))
      (liftHom (𝟙 (G.obj (F.obj X))) ((F ⋙ G).mapProjectiveResolution (P X))
        (S (G.obj (F.obj X))))) (Category.id_comp (𝟙 (G.obj (F.obj X))))
  have h := HomotopyCategory.eq_of_homotopy φ.hom ψ.hom
    (liftHomotopy (𝟙 (G.obj (F.obj X))) _ _ φ.hom_comp_π ψ.hom_comp_π)
  simpa only [φ, ψ, η, Hom.cast_hom, Hom.comp_hom,
    Functor.mapProjectiveResolutionHom_hom, liftHom_hom,
    Functor.mapProjectiveResolutionCompHom, Functor.mapProjectiveResolutionCompIso] using h

/-- Supplied-family coefficient comparisons compose as a whole native functor square. -/
theorem suppliedCoefficientComparison_comp
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y)
    (S : ∀ Z : E, ProjectiveResolution Z) :
    (Functor.associator (suppliedModels P) (F.mapHomotopyCategory (.down ℕ))
        (G.mapHomotopyCategory (.down ℕ))).inv ≫
      whiskerRight (suppliedCoefficientComparison F P Q).hom (G.mapHomotopyCategory (.down ℕ)) ≫
      (Functor.associator F (suppliedModels Q) (G.mapHomotopyCategory (.down ℕ))).hom ≫
      whiskerLeft F (suppliedCoefficientComparison G Q S).hom ≫
      (Functor.associator F G (suppliedModels S)).inv =
    whiskerLeft (suppliedModels P)
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.down ℕ)).hom ≫
      (suppliedCoefficientComparison (F ⋙ G) P S).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.associator, whiskerRight, whiskerLeft,
    Category.id_comp, Category.comp_id] using
      suppliedCoefficientComparison_comp_app F G P Q S X

end CategoryTheory.ProjectiveResolution
