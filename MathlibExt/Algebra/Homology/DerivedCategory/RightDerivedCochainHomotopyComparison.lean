/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# The cochain and homotopy units of an unbounded right derived functor

The termwise functor followed by cochain localization factors canonically
through the homotopy category. Left-whiskering by the homotopy quotient is
fully faithful, so this factorization is a left Kan extension. Pasting it
with a right-derived unit on the homotopy category gives a genuine
right-derived unit along cochain localization.

Native derived-functor uniqueness therefore compares any cochain model
with any homotopy model and preserves their actual units. In a
Grothendieck abelian source, K-injective resolutions supply the homotopy
model and hence the cochain model. No functorial replacement or amplitude
bound is part of the construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD wG

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original termwise cochain functor factors through the native homotopy quotient. -/
def mapHomotopyDerivedCategoryFactors :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ≅
      HomotopyCategory.quotient C (.up ℤ) ⋙
        (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) :=
  isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso D).symm ≪≫
    (associator (F.mapHomologicalComplex (.up ℤ))
      (HomotopyCategory.quotient D (.up ℤ)) DerivedCategory.Qh).symm ≪≫
    isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).symm DerivedCategory.Qh ≪≫
    associator (HomotopyCategory.quotient C (.up ℤ))
      (F.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh

/-- Transport the actual homotopy unit through the original cochain-localization factors. -/
def cochainUnitOfHomotopy (R : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R) :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R :=
  F.mapHomotopyDerivedCategoryFactors.hom ≫
    whiskerLeft (HomotopyCategory.quotient C (.up ℤ)) α ≫
    (associator (HomotopyCategory.quotient C (.up ℤ)) DerivedCategory.Qh R).inv ≫
    whiskerRight (DerivedCategory.quotientCompQhIso C).hom R

/-- Every component uses the original localization comparisons and the actual homotopy unit. -/
theorem cochainUnitOfHomotopy_app (R : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (K : CochainComplex C ℤ) :
    (F.cochainUnitOfHomotopy R α).app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
        α.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≫
        R.map ((DerivedCategory.quotientCompQhIso C).hom.app K) := by
  simp only [cochainUnitOfHomotopy, mapHomotopyDerivedCategoryFactors,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

/-- The transported unit has the genuine right-derived universal property along cochain Q. -/
theorem isRightDerivedFunctor_cochainUnitOfHomotopy
    (R : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))] :
    R.IsRightDerivedFunctor (F.cochainUnitOfHomotopy R α)
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let q := HomotopyCategory.quotient C (.up ℤ)
  haveI hId : G.IsLeftKanExtension (𝟙 (q ⋙ G)) :=
    ⟨⟨StructuredArrow.mkIdInitial⟩⟩
  haveI hFactor : G.IsLeftKanExtension F.mapHomotopyDerivedCategoryFactors.hom := by
    have h : G.IsLeftKanExtension
        (F.mapHomotopyDerivedCategoryFactors.hom ≫ 𝟙 (q ⋙ G)) := inferInstance
    have hη : F.mapHomotopyDerivedCategoryFactors.hom ≫ 𝟙 (q ⋙ G) =
        F.mapHomotopyDerivedCategoryFactors.hom := Category.comp_id _
    exact hη ▸ h
  haveI hDerived : R.IsLeftKanExtension α :=
    IsRightDerivedFunctor.isLeftKanExtension R α (HomotopyCategory.quasiIso C (.up ℤ))
  rw [isRightDerivedFunctor_iff_isLeftKanExtension]
  exact (isLeftKanExtension_iff_postcompose F.mapHomotopyDerivedCategoryFactors.hom
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (DerivedCategory.quotientCompQhIso C) α (F.cochainUnitOfHomotopy R α) rfl).mp
      inferInstance

section GivenModels

variable (R : DerivedCategory C ⥤ DerivedCategory D)
  (ε : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ R)
  [R.IsRightDerivedFunctor ε (HomologicalComplex.quasiIso C (.up ℤ))]
  (T : DerivedCategory C ⥤ DerivedCategory D)
  (α : F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ T)
  [T.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]

/-- Native uniqueness compares the two actual derived models through their universal units. -/
def rightDerivedCochainHomotopyIso : R ≅ T := by
  haveI hT := F.isRightDerivedFunctor_cochainUnitOfHomotopy T α
  exact rightDerivedUnique R T ε (F.cochainUnitOfHomotopy T α)
    (HomologicalComplex.quasiIso C (.up ℤ))

/-- The comparison carries the original cochain unit to the transported homotopy unit. -/
theorem rightDerivedCochainHomotopyIso_unit :
    ε ≫ whiskerLeft DerivedCategory.Q (F.rightDerivedCochainHomotopyIso R ε T α).hom =
      F.cochainUnitOfHomotopy T α := by
  haveI hT := F.isRightDerivedFunctor_cochainUnitOfHomotopy T α
  change ε ≫ whiskerLeft DerivedCategory.Q
      (rightDerivedNatTrans R T ε (F.cochainUnitOfHomotopy T α)
        (HomologicalComplex.quasiIso C (.up ℤ))
        (𝟙 (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q))) = _
  simpa only [Category.id_comp] using
    rightDerivedNatTrans_fac R T ε (F.cochainUnitOfHomotopy T α)
      (HomologicalComplex.quasiIso C (.up ℤ))
      (𝟙 (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q))

/-- The inverse comparison retains the same original cochain unit. -/
theorem rightDerivedCochainHomotopyIso_unit_inv :
    F.cochainUnitOfHomotopy T α ≫
        whiskerLeft DerivedCategory.Q (F.rightDerivedCochainHomotopyIso R ε T α).inv = ε := by
  haveI hT := F.isRightDerivedFunctor_cochainUnitOfHomotopy T α
  change F.cochainUnitOfHomotopy T α ≫ whiskerLeft DerivedCategory.Q
      (rightDerivedNatTrans T R (F.cochainUnitOfHomotopy T α) ε
        (HomologicalComplex.quasiIso C (.up ℤ))
        (𝟙 (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q))) = _
  simpa only [Category.id_comp] using
    rightDerivedNatTrans_fac T R (F.cochainUnitOfHomotopy T α) ε
      (HomologicalComplex.quasiIso C (.up ℤ))
      (𝟙 (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q))

/-- Every actual derived input map commutes with the unit-preserving comparison. -/
theorem rightDerivedCochainHomotopyIso_naturality
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    R.map f ≫ (F.rightDerivedCochainHomotopyIso R ε T α).hom.app Y =
      (F.rightDerivedCochainHomotopyIso R ε T α).hom.app X ≫ T.map f :=
  (F.rightDerivedCochainHomotopyIso R ε T α).hom.naturality f

end GivenModels

section Grothendieck

variable [IsGrothendieckAbelian.{wG} C]

/-- K-injective homotopy derivation supplies the original cochain right derived functor. -/
instance hasRightDerivedFunctor_mapCochain_via_homotopy :
    (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let T := G.totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let α := G.totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  haveI hT := F.isRightDerivedFunctor_cochainUnitOfHomotopy T α
  exact HasRightDerivedFunctor.mk' (RF := T) (α := F.cochainUnitOfHomotopy T α)
    (W := HomologicalComplex.quasiIso C (.up ℤ))

/-- The native total derived functor of the original termwise cochain functor. -/
abbrev rightDerivedFunctorCochain : DerivedCategory C ⥤ DerivedCategory D :=
  (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived
    DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))

/-- Its original native universal unit, without a chosen replacement. -/
abbrev rightDerivedFunctorCochainUnit :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ F.rightDerivedFunctorCochain :=
  (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).totalRightDerivedUnit
    DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))

/-- The canonical cochain and homotopy total right-derived functors agree. -/
def rightDerivedFunctorCochainHomotopyIso :
    F.rightDerivedFunctorCochain ≅
      (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) :=
  F.rightDerivedCochainHomotopyIso F.rightDerivedFunctorCochain
    F.rightDerivedFunctorCochainUnit
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
    ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))

/-- The canonical isomorphism preserves the original cochain localization unit. -/
theorem rightDerivedFunctorCochainHomotopyIso_unit :
    F.rightDerivedFunctorCochainUnit ≫
        whiskerLeft DerivedCategory.Q F.rightDerivedFunctorCochainHomotopyIso.hom =
      F.cochainUnitOfHomotopy
        ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
        ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))) :=
  F.rightDerivedCochainHomotopyIso_unit _ _ _ _

end Grothendieck

end CategoryTheory.Functor
