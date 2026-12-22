/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusSingleCoefficient

/-!
# Resolution classes in bounded-above singleton cohomology

A class in the mapped projective resolution is localized, transported
through the projective-complex computation, and mapped by the resolution
augmentation. The ordinary reader and singleton counit retain this class
and the original augmentation; input classes are formed before any reader.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- Localization and the actual forward augmentation place a resolution class in singleton cohomology. -/
def minusResolutionCohomologyClassMap (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology n ⟶
      (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).obj
        (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) :=
  (DerivedCategory.homologyFunctorFactors D n).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex) ≫
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
      ((F.leftDerivedFunctorMinusObjIso P.cochainMinusModel).inv ≫
        F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation))

/-- Class transport agrees with the inverse cohomology model isomorphism. -/
theorem minusResolutionCohomologyClassMap_eq_model_inv (n : ℤ) :
    P.minusResolutionCohomologyClassMap F n = (P.minusSingleModelCohomologyIso F n).inv := by
  simp only [minusResolutionCohomologyClassMap, minusSingleModelCohomologyIso,
    minusSingleModelIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.mapIso_hom, asIso_hom, Functor.map_comp]

/-- The model computation recovers the same original resolution class. -/
@[reassoc (attr := simp)]
theorem minusResolutionCohomologyClassMap_model (n : ℤ) :
    P.minusResolutionCohomologyClassMap F n ≫ (P.minusSingleModelCohomologyIso F n).hom = 𝟙 _ := by
  rw [P.minusResolutionCohomologyClassMap_eq_model_inv F n, Iso.inv_hom_id]

/-- The singleton counit reads the actual mapped augmentation of the class. -/
@[reassoc]
theorem minusResolutionCohomologyClassMap_cochainCounit (n : ℤ) :
    P.minusResolutionCohomologyClassMap F n ≫ minusSingleCohomologyCounit (X := X) F n =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map P.π') n := by
  rw [← P.minusSingleModelCohomologyIso_augmentation F n, ← Category.assoc,
    P.minusResolutionCohomologyClassMap_model F n, Category.id_comp]

/-- Ordinary left derivation reads the same resolution class through extension homology. -/
@[reassoc]
theorem minusResolutionCohomologyClassMap_reader (p : ℕ) :
    P.minusResolutionCohomologyClassMap F (-(p : ℤ)) ≫ (P.minusSingleReaderIso F p).hom =
      (P.coefficientExtendHomologyIso F p).hom ≫ (P.isoLeftDerivedObj F p).inv := by
  simp only [minusSingleReaderIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    minusResolutionCohomologyClassMap_model_assoc, Category.id_comp]

/-- The degree-zero canonical counit preserves the original augmentation readout. -/
@[reassoc]
theorem minusResolutionCohomologyClassMap_counit :
    P.minusResolutionCohomologyClassMap F 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app X =
      P.actualSingleCounitReadout F := by
  rw [F.leftDerivedFunctorMinusSingleCounit_resolution P, ← Category.assoc,
    P.minusResolutionCohomologyClassMap_model F 0, Category.id_comp]

/-- Resolution class transport is natural in the coefficient transformation. -/
@[reassoc]
theorem minusResolutionCohomologyClassMap_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (n : ℤ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex) n ≫
        P.minusResolutionCohomologyClassMap G n =
      P.minusResolutionCohomologyClassMap F n ≫
        (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
          (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) := by
  apply (cancel_mono (P.minusSingleModelCohomologyIso G n).hom).1
  simp only [Category.assoc]
  rw [P.minusResolutionCohomologyClassMap_model G n, Category.comp_id,
    P.minusSingleModelCohomologyIso_coefficient_naturality F α n,
    P.minusResolutionCohomologyClassMap_model_assoc F n, Category.id_comp]

/-- Resolution class transport is natural in strict resolution maps. -/
@[reassoc]
theorem minusResolutionCohomologyClassMap_naturality {Y : C} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n ≫
        Q.minusResolutionCohomologyClassMap F n =
      P.minusResolutionCohomologyClassMap F n ≫
        (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
          (F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map (singleMinusInputMap f))) := by
  apply (cancel_mono (Q.minusSingleModelCohomologyIso F n).hom).1
  simp only [Category.assoc]
  rw [Q.minusResolutionCohomologyClassMap_model F n, Category.comp_id,
    P.minusSingleModelCohomologyIso_naturality F Q φ n,
    P.minusResolutionCohomologyClassMap_model_assoc F n, Category.id_comp]

end CategoryTheory.ProjectiveResolution
