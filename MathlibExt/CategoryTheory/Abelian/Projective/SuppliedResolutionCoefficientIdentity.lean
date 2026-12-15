/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorIdentity
public import MathlibExt.Algebra.Homology.HomotopyCategory.MapFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Identity coefficient transport of actual supplied projective models

The native identity transport on homotopy categories reads the native
identity comparison of the original complex. Its original augmentation
and native lift homotopy identify the supplied coefficient comparison
with the original comparison between the two supplied families. The
whole identity square uses only native unitors and existing model maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Actual native augmented maps prove the pointwise identity coefficient square. -/
theorem suppliedCoefficientComparison_id_app (P Q : ∀ X : C, ProjectiveResolution X) (X : C) :
    (suppliedCoefficientComparison (𝟭 C) P Q).hom.app X =
      (Functor.mapHomotopyCategoryIdIso (.down ℕ)).hom.app ((suppliedModels P).obj X) ≫
        (suppliedComparison P Q).hom.app X := by
  rw [suppliedCoefficientComparison_hom_app,
    Functor.mapHomotopyCategoryIdIso_original_hom, suppliedComparison_hom_app,
    ← (HomotopyCategory.quotient C _).map_comp]
  let φ := Hom.cast (Hom.comp (Functor.mapProjectiveResolutionIdHom (P X))
    (liftHom (𝟙 X) (P X) (Q X))) (Category.id_comp (𝟙 X))
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 X) _ _
      (liftHom (𝟙 X) ((𝟭 C).mapProjectiveResolution (P X)) (Q X)).hom_comp_π φ.hom_comp_π)

/-- Identity coefficient comparison uses the original family comparison and native unitors. -/
theorem suppliedCoefficientComparison_id (P Q : ∀ X : C, ProjectiveResolution X) :
    (suppliedCoefficientComparison (𝟭 C) P Q).hom ≫ (Functor.leftUnitor (suppliedModels Q)).hom =
      whiskerLeft (suppliedModels P) (Functor.mapHomotopyCategoryIdIso (.down ℕ)).hom ≫
        (Functor.rightUnitor (suppliedModels P)).hom ≫ (suppliedComparison P Q).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.leftUnitor, Functor.rightUnitor, whiskerLeft,
    Category.id_comp, Category.comp_id] using suppliedCoefficientComparison_id_app P Q X

end CategoryTheory.ProjectiveResolution
