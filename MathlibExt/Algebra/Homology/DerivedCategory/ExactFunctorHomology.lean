/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Exact functors and homology on derived categories

Let `F : C ⥤ D` be an additive functor between abelian categories that preserves
finite limits and finite colimits. The induced functor on derived categories commutes
naturally with homology in every integer degree. On cochain complexes, the comparison
commutes with the quotient functor `Q` and the short-complex homology comparison.

The two abelian categories, their morphism universes and their chosen
derived-category universes are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

universe uC vC uD vD uA vA wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev exactComplexHomologyComparison (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
  isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C (.up ℤ) n)
    (ShortComplex.homologyFunctorIso F)

private def exactDerivedHomologyLiftingLeft (n : ℤ) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) :=
  ⟨(associator DerivedCategory.Q F.mapDerivedCategory
      (DerivedCategory.homologyFunctor D n)).symm ≪≫
    isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D n) ≪≫
    associator (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      (DerivedCategory.homologyFunctor D n) ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.homologyFunctorFactors D n)⟩

private def exactDerivedHomologyLiftingRight (n : ℤ) :
    Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C n ⋙ F) :=
  ⟨(associator DerivedCategory.Q (DerivedCategory.homologyFunctor C n) F).symm ≪≫
    isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n) F⟩

/-- The exact functor induced on derived categories commutes naturally
with homology, by localization of the native physical comparison. -/
def mapDerivedCategoryHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ≅
      DerivedCategory.homologyFunctor C n ⋙ F := by
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) :=
    ⟨(associator DerivedCategory.Q F.mapDerivedCategory
        (DerivedCategory.homologyFunctor D n)).symm ≪≫
      isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D n) ≪≫
      associator (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
        (DerivedCategory.homologyFunctor D n) ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
        (DerivedCategory.homologyFunctorFactors D n)⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C n ⋙ F) :=
    ⟨(associator DerivedCategory.Q (DerivedCategory.homologyFunctor C n) F).symm ≪≫
      isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n) F⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C (.up ℤ) n)
      (ShortComplex.homologyFunctorIso F))

/-- On the original cochain complex, the forward comparison is exactly
the native quotient-factorization maps and short-complex homology map. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.hom.app K) ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((K.sc n).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K) := by
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) :=
    ⟨(associator DerivedCategory.Q F.mapDerivedCategory
        (DerivedCategory.homologyFunctor D n)).symm ≪≫
      isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D n) ≪≫
      associator (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
        (DerivedCategory.homologyFunctor D n) ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
        (DerivedCategory.homologyFunctorFactors D n)⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C n ⋙ F) :=
    ⟨(associator DerivedCategory.Q (DerivedCategory.homologyFunctor C n) F).symm ≪≫
      isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n) F⟩
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (exactComplexHomologyComparison F n).hom).app (DerivedCategory.Q.obj K) = _
  exact (Localization.liftNatTrans_app ..).trans (by
    simp [Localization.Lifting.iso, exactDerivedHomologyLiftingLeft,
      exactDerivedHomologyLiftingRight, exactComplexHomologyComparison,
      ShortComplex.homologyFunctorIso, Category.assoc])

/-- The inverse has the same original quotient and physical coordinates,
in the reverse order. -/
theorem mapDerivedCategoryHomologyIso_inv_app_Q (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).inv.app (DerivedCategory.Q.obj K) =
      F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
        ((K.sc n).mapHomologyIso F).inv ≫
        (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.inv.app K) := by
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) :=
    ⟨(associator DerivedCategory.Q F.mapDerivedCategory
        (DerivedCategory.homologyFunctor D n)).symm ≪≫
      isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D n) ≪≫
      associator (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
        (DerivedCategory.homologyFunctor D n) ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
        (DerivedCategory.homologyFunctorFactors D n)⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C n ⋙ F) :=
    ⟨(associator DerivedCategory.Q (DerivedCategory.homologyFunctor C n) F).symm ≪≫
      isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n) F⟩
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ))
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F)
    (F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n)
    (DerivedCategory.homologyFunctor C n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n)
    (exactComplexHomologyComparison F n).inv).app (DerivedCategory.Q.obj K) = _
  exact (Localization.liftNatTrans_app ..).trans (by
    simp [Localization.Lifting.iso, exactDerivedHomologyLiftingLeft,
      exactDerivedHomologyLiftingRight, exactComplexHomologyComparison,
      ShortComplex.homologyFunctorIso, Category.assoc])

/-- The cochain quotient square commutes with the short-complex homology comparison. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_Q_square (K : CochainComplex C ℤ) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        (F.mapDerivedCategoryFactors.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
      ((K.sc n).mapHomologyIso F).hom =
      (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj K) ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) := by
  simp only [mapDerivedCategoryHomologyIso_hom_app_Q, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id_app]
  rw [Functor.map_id, Category.comp_id]

/-- The inverse comparison commutes with the cochain quotient and homology factorization maps. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_Q_inv_square (K : CochainComplex C ℤ) (n : ℤ) :
    (mapDerivedCategoryHomologyIso F n).inv.app (DerivedCategory.Q.obj K) ≫
      (DerivedCategory.homologyFunctor D n).map
        (F.mapDerivedCategoryFactors.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
        ((K.sc n).mapHomologyIso F).inv := by
  simp only [mapDerivedCategoryHomologyIso_inv_app_Q, Category.assoc,
    ← (DerivedCategory.homologyFunctor D n).map_comp_assoc,
    Iso.inv_hom_id_app, Functor.map_id, Category.id_comp, Category.comp_id]

/-- The constructed comparison commutes with actual morphisms in the
original derived category. -/
@[reassoc]
theorem mapDerivedCategoryHomologyIso_hom_naturality (n : ℤ)
    {K L : DerivedCategory C} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f) ≫
        (mapDerivedCategoryHomologyIso F n).hom.app L =
      (mapDerivedCategoryHomologyIso F n).hom.app K ≫
        F.map ((DerivedCategory.homologyFunctor C n).map f) :=
  (mapDerivedCategoryHomologyIso F n).hom.naturality f

section Coefficients

variable {A : Type uA} [Category.{vA} A]
  (ΓC : C ⥤ A) (ΓD : D ⥤ A) (τ : ΓC ⟶ F ⋙ ΓD)

/-- Applying `τ` to homology and then the inverse exact-functor homology comparison
gives a natural cohomology map with coefficients in `ΓD`. -/
def derivedCohomologyCoefficientMap (n : ℤ) :
    DerivedCategory.homologyFunctor C n ⋙ ΓC ⟶
      F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ⋙ ΓD :=
  whiskerLeft (DerivedCategory.homologyFunctor C n) τ ≫
    (associator (DerivedCategory.homologyFunctor C n) F ΓD).inv ≫
    (isoWhiskerRight (mapDerivedCategoryHomologyIso F n).symm ΓD).hom ≫
    (associator F.mapDerivedCategory (DerivedCategory.homologyFunctor D n) ΓD).hom

theorem derivedCohomologyCoefficientMap_app (n : ℤ) (K : DerivedCategory C) :
    (derivedCohomologyCoefficientMap F ΓC ΓD τ n).app K =
      τ.app ((DerivedCategory.homologyFunctor C n).obj K) ≫
        ΓD.map ((mapDerivedCategoryHomologyIso F n).inv.app K) := by
  change τ.app ((DerivedCategory.homologyFunctor C n).obj K) ≫ 𝟙 _ ≫
    ΓD.map ((mapDerivedCategoryHomologyIso F n).inv.app K) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- On the original complex, the same coefficient map is read through
the physical short-complex comparison and the native quotient charts. -/
@[reassoc]
theorem derivedCohomologyCoefficientMap_Q_square (K : CochainComplex C ℤ) (n : ℤ) :
    ΓC.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K) ≫
      τ.app (K.homology n) ≫ ΓD.map (((K.sc n).mapHomologyIso F).inv) =
      (derivedCohomologyCoefficientMap F ΓC ΓD τ n).app (DerivedCategory.Q.obj K) ≫
        ΓD.map ((DerivedCategory.homologyFunctor D n).map
          (F.mapDerivedCategoryFactors.hom.app K) ≫
          (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
  simp only [derivedCohomologyCoefficientMap_app, Category.assoc]
  rw [← ΓD.map_comp, mapDerivedCategoryHomologyIso_Q_inv_square, ΓD.map_comp]
  simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj,
    HomologicalComplex.homologyFunctor_obj] using
    congrArg (fun k => k ≫ ΓD.map (((K.sc n).mapHomologyIso F).inv))
      (τ.naturality ((DerivedCategory.homologyFunctorFactors C n).hom.app K))

end Coefficients

end CategoryTheory.Functor
