/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Injective resolutions in the bounded derived category

Let I be an injective resolution of X in an abelian category C with enough
injectives, and let F : C → D be an additive functor to an abelian category.
Extending I by zero to integer degrees gives a bounded-below complex I and
a quasi-isomorphism X[0] → I. The derived unit at I identifies F(I) with
R⁺F(X[0]). The resulting isomorphisms preserve the augmentation and are
natural in strict resolution maps, on complexes and in every cohomology
degree. The construction uses the cochain and homotopy quotient isomorphisms.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The single cochain complex X[0], viewed as a bounded-below complex. -/
def singlePlusInput (X : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj X, ⟨0, inferInstance⟩⟩

/-- The map X[0] → Y[0] induced by a morphism X → Y. -/
def singlePlusInputMap {X Y : C} (f : X ⟶ Y) : singlePlusInput X ⟶ singlePlusInput Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

/-- The resolution extended by zero to integer degrees, viewed as a bounded-below complex. -/
def cochainPlusModel {X : C} (I : InjectiveResolution X) : CochainComplex.Plus C :=
  ⟨I.cochainComplex, ⟨0, inferInstance⟩⟩

/-- The augmentation X[0] → I of the extended injective resolution. -/
def plusModelUnit {X : C} (I : InjectiveResolution X) : singlePlusInput X ⟶ I.cochainPlusModel :=
  ObjectProperty.homMk I.ι'

instance {X : C} (I : InjectiveResolution X) : QuasiIso I.plusModelUnit.hom :=
  inferInstanceAs (QuasiIso I.ι')

instance {X : C} (I : InjectiveResolution X) (n : ℤ) : Injective (I.cochainPlusModel.obj.X n) :=
  inferInstanceAs (Injective (I.cochainComplex.X n))

/-- Localization inverts the augmentation of an injective resolution. -/
instance localizedPlusModelUnit_isIso {X : C} (I : InjectiveResolution X) :
    IsIso (DerivedCategory.Plus.Q.map I.plusModelUnit) :=
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) I.plusModelUnit (by
    change QuasiIso I.ι'
    infer_instance)

/-- The map of extended bounded-below complexes induced by a strict resolution map. -/
def plusModelMap {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) : I.cochainPlusModel ⟶ J.cochainPlusModel :=
  ObjectProperty.homMk φ.hom'

/-- A strict resolution map commutes with the augmentations and the map of single complexes. -/
@[reassoc]
theorem plusModelUnit_naturality {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    I.plusModelUnit ≫ plusModelMap φ = singlePlusInputMap f ≫ J.plusModelUnit := by
  ext : 1
  exact φ.ι'_comp_hom'

/-- The localization of the single cochain complex is the single object in the bounded derived
category. -/
def singlePlusInputIso (X : C) :
    DerivedCategory.Plus.Q.obj (singlePlusInput X) ≅ (DerivedCategory.Plus.singleFunctor C 0).obj X :=
  (DerivedCategory.Plus.ι (C := C)).preimageIso ((DerivedCategory.singleFunctorIsoCompQ C 0).symm.app X)

/-- After inclusion into the derived category, the single-object comparison equals the
single-functor localization isomorphism. -/
theorem singlePlusInputIso_hom (X : C) :
    (DerivedCategory.Plus.ι (C := C)).map (singlePlusInputIso X).hom =
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X :=
  (DerivedCategory.Plus.ι (C := C)).map_preimage _

/-- After inclusion into the derived category, the inverse comparison equals the inverse
single-functor localization isomorphism. -/
theorem singlePlusInputIso_inv (X : C) :
    (DerivedCategory.Plus.ι (C := C)).map (singlePlusInputIso X).inv =
      (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X := by
  apply (cancel_mono (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X).1
  rw [← singlePlusInputIso_hom, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Iso.hom_inv_id_app]

/-- The single-object comparison is natural in morphisms of X. -/
@[reassoc]
theorem singlePlusInputIso_naturality {X Y : C} (f : X ⟶ Y) :
    DerivedCategory.Plus.Q.map (singlePlusInputMap f) ≫ (singlePlusInputIso Y).hom =
      (singlePlusInputIso X).hom ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  simp only [Functor.map_comp, singlePlusInputIso_hom]
  change DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f) ≫
    (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Y =
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X ≫ (DerivedCategory.singleFunctor C 0).map f
  exact (DerivedCategory.singleFunctorIsoCompQ C 0).inv.naturality f

variable {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- The extended injective resolution gives F(I) ≅ R⁺F(X[0]) in the bounded derived category. -/
def plusSingleModelIso :
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≅
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) :=
  F.boundedInjectiveModelDerivedPlusIso I.plusModelUnit ≪≫
    F.rightDerivedFunctorPlus.mapIso (singlePlusInputIso X)

/-- The comparison sends F(X[0] → I) to the derived unit, followed by the single-object isomorphism.
-/
@[reassoc]
theorem plusSingleModelIso_unit :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map I.plusModelUnit) ≫ (I.plusSingleModelIso F).hom =
      F.rightDerivedFunctorPlusUnit.app (singlePlusInput X) ≫
        F.rightDerivedFunctorPlus.map (singlePlusInputIso X).hom := by
  simp only [plusSingleModelIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelDerivedPlusIso_unit]

/-- The injective resolution gives Hⁿ(F(I)) ≅ Hⁿ(R⁺F(X[0])) for every integer n. -/
def plusSingleModelCohomologyIso (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
  F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (F.rightDerivedFunctorPlus.mapIso (singlePlusInputIso X))

/-- The cohomology comparison is induced by the same isomorphism in the bounded derived category. -/
theorem plusSingleModelCohomologyIso_hom (n : ℤ) :
    (I.plusSingleModelCohomologyIso F n).hom =
      (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (I.plusSingleModelIso F).hom := by
  simp only [plusSingleModelCohomologyIso, plusSingleModelIso,
    Functor.boundedInjectiveModelRightDerivedPlusCohomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]

/-- The cohomology map of the augmentation gives the cohomology unit, followed by the single-object
isomorphism. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_unit (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') n ≫
        (I.plusSingleModelCohomologyIso F n).hom =
      F.rightDerivedPlusCohomologyUnit (singlePlusInput X) n ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (singlePlusInputIso X).hom) := by
  simp only [plusSingleModelCohomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelRightDerivedPlusCohomologyIso_unit]

/-- The bounded-derived comparison is natural in strict injective-resolution maps over X → Y. -/
@[reassoc]
theorem plusSingleModelIso_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (plusModelMap φ)) ≫ (J.plusSingleModelIso F).hom =
      (I.plusSingleModelIso F).hom ≫ F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor C 0).map f) := by
  simp only [plusSingleModelIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelDerivedPlusIso_naturality I.plusModelUnit J.plusModelUnit
    (singlePlusInputMap f) (plusModelMap φ) (plusModelUnit_naturality φ), Category.assoc,
    ← Functor.map_comp, singlePlusInputIso_naturality, Functor.map_comp, ← Category.assoc]

/-- The cohomology comparison is natural in strict injective-resolution maps over X → Y. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n ≫
        (J.plusSingleModelCohomologyIso F n).hom =
      (I.plusSingleModelCohomologyIso F n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  simp only [plusSingleModelCohomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality I.plusModelUnit J.plusModelUnit
    (singlePlusInputMap f) (plusModelMap φ) (plusModelUnit_naturality φ) n, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, singlePlusInputIso_naturality,
    Functor.map_comp, Functor.map_comp, ← Category.assoc]

/-- The bounded-below homotopy class of the extended injective resolution. -/
def homotopyPlusModel : HomotopyCategory.Plus C :=
  (HomotopyCategory.Plus.quotient C).obj I.cochainPlusModel

/-- The single object is isomorphic to the localized homotopy class of its injective resolution. -/
def singleHomotopyModelIso : (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
    DerivedCategory.Plus.Qh.obj I.homotopyPlusModel :=
  (singlePlusInputIso X).symm ≪≫ asIso (DerivedCategory.Plus.Q.map I.plusModelUnit) ≪≫
    ((DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel).symm

/-- The derived unit is invertible on the extended injective resolution. -/
instance plusModelUnit_isIso : IsIso (F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel) := by
  rw [← F.boundedInjectiveModelDerivedPlusIso_localizedUnit I.plusModelUnit]
  infer_instance

/-- The derived unit on the homotopy class, expressed through the cochain quotient isomorphisms. -/
def homotopyModelUnitIso :
    DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj I.homotopyPlusModel) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj I.homotopyPlusModel) :=
  (DerivedCategory.Plus.quotientCompQhIso D).app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≪≫
    asIso (F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel) ≪≫
    (F.rightDerivedFunctorPlus.mapIso
      ((DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel)).symm

/-- The isomorphism obtained from the cochain unit equals the unit on the homotopy class. -/
theorem homotopyModelUnitIso_hom :
    (I.homotopyModelUnitIso F).hom = F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel := by
  simp only [homotopyModelUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_inv,
    F.rightDerivedFunctorPlusUnit_app, Functor.quotientCompMapHomotopyCategoryPlusIso,
    Iso.refl_inv, NatTrans.id_app, Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  change (DerivedCategory.Plus.quotientCompQhIso D).hom.app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
    (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
    F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel ≫
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app I.cochainPlusModel) ≫
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).inv.app I.cochainPlusModel) = _
  rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]

instance homotopyModelUnit_isIso : IsIso (F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel) := by
  rw [← I.homotopyModelUnitIso_hom F]
  infer_instance

/-- Comparison through the localized resolution recovers the homotopy unit after the quotient
isomorphism. -/
@[reassoc]
theorem plusSingleModelIso_homotopyUnit :
    (I.plusSingleModelIso F).hom ≫ F.rightDerivedFunctorPlus.map I.singleHomotopyModelIso.hom =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
        F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel := by
  have ha : (I.plusSingleModelIso F).hom ≫ F.rightDerivedFunctorPlus.map I.singleHomotopyModelIso.hom =
      (F.boundedInjectiveModelDerivedPlusIso I.plusModelUnit).hom ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map I.plusModelUnit) ≫
        F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).inv.app I.cochainPlusModel) := by
    simp only [plusSingleModelIso, singleHomotopyModelIso, Iso.trans_hom, Iso.symm_hom,
      asIso_hom, Functor.mapIso_hom, ← Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_assoc, Functor.map_id, Category.id_comp]
  rw [ha, ← Category.assoc, F.boundedInjectiveModelDerivedPlusIso_localizedUnit I.plusModelUnit]
  simp only [F.rightDerivedFunctorPlusUnit_app, Functor.quotientCompMapHomotopyCategoryPlusIso,
    Iso.refl_inv, NatTrans.id_app, Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]

end CategoryTheory.InjectiveResolution
