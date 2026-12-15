/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientTransport
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoherence

/-!
# Source and target coherence of supplied-model coefficient transport

The coefficient comparison has the actual native identity lift from the
mapped original model to the supplied target model. Native lift
homotopies prove its compatibility with changing either original family.
The squares use the native map on homotopy categories and retain the
actual mapped augmentations; no target-model comparison is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]

/-- The coefficient comparison uses the actual native identity lift of the mapped original model. -/
theorem suppliedCoefficientComparison_hom_app
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y) (X : C) :
    (suppliedCoefficientComparison F P Q).hom.app X =
      (HomotopyCategory.quotient D _).map
        (lift (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))) := rfl

/-- Any original augmented identity lift gives the same coefficient-comparison component. -/
theorem suppliedCoefficientComparison_hom_app_of_hom
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y) (X : C)
    (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution (P X)) (Q (F.obj X))
      (𝟙 (F.obj X))) :
    (suppliedCoefficientComparison F P Q).hom.app X =
      (HomotopyCategory.quotient D _).map φ.hom := by
  rw [suppliedCoefficientComparison_hom_app]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 (F.obj X)) _ _
      (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))).hom_comp_π
      φ.hom_comp_π)

/-- Changing the target supplied family gives the same actual coefficient transport. -/
theorem suppliedCoefficientComparison_target
    (P : ∀ X : C, ProjectiveResolution X) (Q S : ∀ Y : D, ProjectiveResolution Y) :
    (suppliedCoefficientComparison F P Q).hom ≫ whiskerLeft F (suppliedComparison Q S).hom =
      (suppliedCoefficientComparison F P S).hom := by
  ext X
  change (suppliedCoefficientComparison F P Q).hom.app X ≫
      (suppliedComparison Q S).hom.app (F.obj X) =
        (suppliedCoefficientComparison F P S).hom.app X
  rw [suppliedCoefficientComparison_hom_app, suppliedComparison_hom_app,
    suppliedCoefficientComparison_hom_app, ← (HomotopyCategory.quotient D _).map_comp]
  have h := HomotopyCategory.eq_of_homotopy _ _
    (liftCompHomotopy (𝟙 (F.obj X)) (𝟙 (F.obj X))
      (F.mapProjectiveResolution (P X)) (Q (F.obj X)) (S (F.obj X)))
  simpa only [Category.id_comp] using h.symm

/-- Changing the source supplied family commutes with the native mapped original comparison. -/
theorem suppliedCoefficientComparison_source
    (P P' : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y) :
    whiskerRight (suppliedComparison P P').hom (F.mapHomotopyCategory (.down ℕ)) ≫
        (suppliedCoefficientComparison F P' Q).hom =
      (suppliedCoefficientComparison F P Q).hom := by
  ext X
  change (F.mapHomotopyCategory (.down ℕ)).map ((suppliedComparison P P').hom.app X) ≫
      (suppliedCoefficientComparison F P' Q).hom.app X =
        (suppliedCoefficientComparison F P Q).hom.app X
  rw [suppliedComparison_hom_app, mapHomotopyCategory_resolutionMap,
    suppliedCoefficientComparison_hom_app, suppliedCoefficientComparison_hom_app,
    ← (HomotopyCategory.quotient D _).map_comp]
  let η := Hom.cast (F.mapProjectiveResolutionHom (liftHom (𝟙 X) (P X) (P' X)))
    (F.map_id X)
  let φ := Hom.cast (Hom.comp η
    (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P' X)) (Q (F.obj X))))
    (Category.id_comp (𝟙 (F.obj X)))
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 (F.obj X)) _ _ φ.hom_comp_π
      (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution (P X)) (Q (F.obj X))).hom_comp_π)

/-- Changing both original families gives the same coefficient comparison in one actual square. -/
theorem suppliedCoefficientComparison_both
    (P P' : ∀ X : C, ProjectiveResolution X) (Q Q' : ∀ Y : D, ProjectiveResolution Y) :
    (whiskerRight (suppliedComparison P P').hom (F.mapHomotopyCategory (.down ℕ)) ≫
        (suppliedCoefficientComparison F P' Q).hom) ≫
        whiskerLeft F (suppliedComparison Q Q').hom =
      (suppliedCoefficientComparison F P Q').hom := by
  rw [suppliedCoefficientComparison_source, suppliedCoefficientComparison_target]

/-- The inverse comparison retains the actual mapped source augmentation. -/
theorem suppliedCoefficientComparison_inv_augmentation
    (P : ∀ X : C, ProjectiveResolution X) (Q : ∀ Y : D, ProjectiveResolution Y) (X : C) :
    (suppliedCoefficientComparison F P Q).inv.app X ≫
        (HomotopyCategory.quotient D _).map (F.mapProjectiveResolution (P X)).π =
      (HomotopyCategory.quotient D _).map (Q (F.obj X)).π := by
  change (HomotopyCategory.quotient D _).map
      (homotopyEquiv (F.mapProjectiveResolution (P X)) (Q (F.obj X))).inv ≫
        (HomotopyCategory.quotient D _).map (F.mapProjectiveResolution (P X)).π = _
  rw [← (HomotopyCategory.quotient D _).map_comp, homotopyEquiv_inv_π]

end CategoryTheory.ProjectiveResolution
