/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyExactFunctorDerivedMap
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionClass

/-!
# Actual image augmentations under an exact additive functor

The native single-complex isomorphism gives the original augmentations
of the images of a supplied projective and injective resolution.
Exactness makes these actual image maps quasi-isomorphisms. Their
complexes are not required to consist of projective or injective objects.

The native derived factorization computes the two image augmentations.
Only the exact additive functor and the original supplied models are
used; source and target derived-category universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.Functor

universe u v u' v' t t'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C}

/-- The actual original projective augmentation after exact additive functor mapping. -/
def imageProjectiveAugmentation (P : ProjectiveResolution X) :
    (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex ⟶ (singleFunctor D 0).obj (F.obj X) :=
  (F.mapHomologicalComplex (.up ℤ)).map P.π' ≫ (F.mapCochainComplexSingleFunctor 0).hom.app X

/-- The actual original injective augmentation after exact additive functor mapping. -/
def imageInjectiveAugmentation (I : InjectiveResolution Y) :
    (singleFunctor D 0).obj (F.obj Y) ⟶ (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex :=
  (F.mapCochainComplexSingleFunctor 0).inv.app Y ≫ (F.mapHomologicalComplex (.up ℤ)).map I.ι'

/-- Exactness preserves the actual image projective augmentation as a quasi-isomorphism. -/
instance imageProjectiveAugmentation_quasiIso (P : ProjectiveResolution X) :
    QuasiIso (F.imageProjectiveAugmentation P) := by
  dsimp [imageProjectiveAugmentation]
  infer_instance

/-- Exactness preserves the actual image injective augmentation as a quasi-isomorphism. -/
instance imageInjectiveAugmentation_quasiIso (I : InjectiveResolution Y) :
    QuasiIso (F.imageInjectiveAugmentation I) := by
  dsimp [imageInjectiveAugmentation]
  infer_instance

section Derived

variable [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]

/-- The native factorization gives the actual derived projective image augmentation. -/
theorem imageProjectiveAugmentation_map (P : ProjectiveResolution X) :
    DerivedCategory.Q.map (F.imageProjectiveAugmentation P) =
      F.mapDerivedCategoryFactors.inv.app P.cochainComplex ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map P.π') ≫
          (F.mapDerivedCategorySingleFunctor 0).hom.app X := by
  simp only [imageProjectiveAugmentation, Functor.map_comp]
  rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app P.cochainComplex)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← F.mapDerivedCategoryFactors_hom_naturality_assoc P.π',
    ← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app X]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The native factorization gives the actual derived injective image augmentation. -/
theorem imageInjectiveAugmentation_map (I : InjectiveResolution Y) :
    DerivedCategory.Q.map (F.imageInjectiveAugmentation I) =
      (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map I.ι') ≫
          F.mapDerivedCategoryFactors.hom.app I.cochainComplex := by
  simp only [imageInjectiveAugmentation, Functor.map_comp]
  rw [← F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app Y]
  simpa only [Category.assoc] using
    congrArg (fun a => (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫ a)
      (F.mapDerivedCategoryFactors_hom_naturality I.ι').symm

end Derived

end CategoryTheory.Functor
