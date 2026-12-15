/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The native right derived functor on a bounded K-injective model

The native bounded injective replacement of a K-injective complex
is a homotopy equivalence. Its image under an additive functor is
therefore a quasi-isomorphism. Naturality of the original derived
unit proves that the unit on the original K-injective complex is
an isomorphism. A given quasi-isomorphism into that model then
computes the same native right derived functor and its homology.
No preservation of arbitrary quasi-isomorphisms is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive]

/-- The original native derived unit is an Iso on any bounded K-injective complex. -/
theorem rightDerivedFunctorPlusUnit_isIso_of_isKInjective
    (I : CochainComplex.Plus C) [I.obj.IsKInjective] :
    IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  obtain ⟨n, hn⟩ := I.property
  letI : I.obj.IsStrictlyGE n := hn
  obtain ⟨J, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective I n
  let T := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  haveI : T.obj.IsKInjective := by
    change CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj)
    infer_instance
  have hki : homotopyEquivalences C (.up ℤ) i.hom :=
    (CochainComplex.IsKInjective.quasiIso_iff i.hom).mp hi
  have hFi : CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map i) :=
    homotopyEquivalences_le_quasiIso D (.up ℤ) _
      (F.homotopyEquivalences_mapCochainComplexPlus_map i hki)
  letI : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hFi
  letI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  letI : IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    infer_instance
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app T) := by
    change IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj J))
    infer_instance
  have h := F.rightDerivedFunctorPlusUnit.naturality i
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      F.rightDerivedFunctorPlusUnit.app T =
    F.rightDerivedFunctorPlusUnit.app I ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) at h
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app I ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.rightDerivedFunctorPlusUnit.app I)
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))

/-- A quasi-isomorphism into an actual K-injective model computes the native derived value. -/
def rightDerivedFunctorPlusModelIso (A I : CochainComplex.Plus C) [I.obj.IsKInjective]
    (α : A ⟶ I) (hα : CochainComplex.Plus.quasiIso C α) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I) := by
  letI : IsIso (DerivedCategory.Plus.Q.map α) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) α hα
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app I) :=
    rightDerivedFunctorPlusUnit_isIso_of_isKInjective F I
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map α)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app I)).symm

/-- The comparison retains the original localization of the given model map. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_hom_unit
    (A I : CochainComplex.Plus C) [I.obj.IsKInjective]
    (α : A ⟶ I) (hα : CochainComplex.Plus.quasiIso C α) :
    (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫
        F.rightDerivedFunctorPlusUnit.app I =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map α) := by
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app I) :=
    rightDerivedFunctorPlusUnit_isIso_of_isKInjective F I
  change (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map α) ≫
      (asIso (F.rightDerivedFunctorPlusUnit.app I)).inv) ≫
      (asIso (F.rightDerivedFunctorPlusUnit.app I)).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Compatible original maps induce the same native derived/model square. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_naturality
    (A B I J : CochainComplex.Plus C) [I.obj.IsKInjective] [J.obj.IsKInjective]
    (α : A ⟶ I) (β : B ⟶ J)
    (hα : CochainComplex.Plus.quasiIso C α) (hβ : CochainComplex.Plus.quasiIso C β)
    (f : A ⟶ B) (g : I ⟶ J) (h : α ≫ g = f ≫ β) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (rightDerivedFunctorPlusModelIso F B J β hβ).hom =
      (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map g) := by
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app J) :=
    rightDerivedFunctorPlusUnit_isIso_of_isKInjective F J
  apply (cancel_mono (F.rightDerivedFunctorPlusUnit.app J)).mp
  have hn := F.rightDerivedFunctorPlusUnit.naturality g
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map g) ≫
      F.rightDerivedFunctorPlusUnit.app J =
    F.rightDerivedFunctorPlusUnit.app I ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g) at hn
  simp only [Category.assoc, rightDerivedFunctorPlusModelIso_hom_unit,
    rightDerivedFunctorPlusModelIso_hom_unit_assoc, hn,
    ← Functor.map_comp, ← h]

/-- An arbitrary additive coefficient transformation commutes with the same model comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (τ : F ⟶ G)
    (A I : CochainComplex.Plus C) [I.obj.IsKInjective]
    (α : A ⟶ I) (hα : CochainComplex.Plus.quasiIso C α) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        (rightDerivedFunctorPlusModelIso G A I α hα).hom =
      (rightDerivedFunctorPlusModelIso F A I α hα).hom ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app I) := by
  letI : IsIso (G.rightDerivedFunctorPlusUnit.app I) :=
    rightDerivedFunctorPlusUnit_isIso_of_isKInjective G I
  apply (cancel_mono (G.rightDerivedFunctorPlusUnit.app I)).mp
  have hfac := NatTrans.congr_app (CategoryTheory.NatTrans.rightDerivedFunctorPlus_fac τ) I
  change F.rightDerivedFunctorPlusUnit.app I ≫
      τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj I) =
    DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app I) ≫
      G.rightDerivedFunctorPlusUnit.app I at hfac
  simp only [Category.assoc, rightDerivedFunctorPlusModelIso_hom_unit,
    rightDerivedFunctorPlusModelIso_hom_unit_assoc, ← hfac]
  exact (τ.rightDerivedFunctorPlus.naturality (DerivedCategory.Plus.Q.map α)).symm

/-- Homology of the same native derived value is homology of the actual mapped model. -/
def rightDerivedFunctorPlusModelHomologyIso
    (A I : CochainComplex.Plus C) [I.obj.IsKInjective]
    (α : A ⟶ I) (hα : CochainComplex.Plus.quasiIso C α) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)) ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj I.obj).homology n :=
  (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (rightDerivedFunctorPlusModelIso F A I α hα) ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso
      ((DerivedCategory.Plus.QCompιIso D).app (F.mapCochainComplexPlus.obj I)) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj I.obj)

end CategoryTheory.Functor
