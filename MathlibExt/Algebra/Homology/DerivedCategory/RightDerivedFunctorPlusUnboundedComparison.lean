/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of the localization-component calculation are adapted from AxiomMath/Stacks,
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/
ExtendedHomologyDelta.lean and StacksFrontier/Homology/DerivedIndexing/SingleDegreeUnit.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
These cited upstream files name no copyright holder or authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived

/-!
# Bounded-below and unbounded right-derived functors

Let C and D be abelian categories with derived categories, let C have enough
injectives, and let F : C → D be additive. Assume that every integer-indexed
cochain complex in C admits a quasi-isomorphism to a K-injective complex (`hC`).
The bounded-below right derived functor and an unbounded right derived functor
then compute on the same bounded-below complexes of injectives. Their units give
a natural isomorphism after inclusion in the unbounded derived category.

The comparison, unit, naturality and homology laws in `section Comparison` all
use this resolution hypothesis and the specified unbounded functor and unit.
They retain the factorization along cochain maps. In a Grothendieck abelian
category the resolution hypothesis follows from existence of K-injective
resolutions, giving the bounded-to-total specialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- Let `C` and `D` be abelian categories with derived categories, and let `F : C ⥤ D`
be additive. For any functor `RF : DerivedCategory C ⥤ DerivedCategory D` and any natural
transformation `α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
DerivedCategory.Qh ⋙ RF`, restriction to bounded-below homotopy complexes and transport through
`DerivedCategory.Plus.QhCompιIsoιCompQh` gives a natural transformation to
`DerivedCategory.Plus.Qh ⋙ (DerivedCategory.Plus.ι ⋙ RF)`. -/
def rightDerivedFunctorRestrictionUnit
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) :
    HomotopyCategory.Plus.ι C ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Plus.Qh ⋙ (DerivedCategory.Plus.ι ⋙ RF) :=
  whiskerLeft (HomotopyCategory.Plus.ι C) α ≫
    (Functor.associator (HomotopyCategory.Plus.ι C) DerivedCategory.Qh RF).inv ≫
    whiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C).inv RF ≫
    (Functor.associator DerivedCategory.Plus.Qh DerivedCategory.Plus.ι RF).hom

/-- Restricting the unbounded unit does not change its component on the underlying
homotopy complex. -/
theorem rightDerivedFunctorRestrictionUnit_app
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) (K : HomotopyCategory.Plus C) :
    (F.rightDerivedFunctorRestrictionUnit RF α).app K =
      α.app ((HomotopyCategory.Plus.ι C).obj K) := by
  simp only [rightDerivedFunctorRestrictionUnit, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, DerivedCategory.Plus.QhCompιIsoιCompQh_inv_app,
    Functor.map_id, Category.id_comp, Category.comp_id]
  exact (congrArg (fun f => α.app ((HomotopyCategory.Plus.ι C).obj K) ≫ f)
    (RF.map_id ((DerivedCategory.Plus.Qh.obj K).obj))).trans (Category.comp_id _)

variable [EnoughInjectives C]

/-- The bounded-below unit `F.rightDerivedFunctorPlusUnith`, followed by inclusion
in the unbounded derived category. Its source is the same termwise functor as the
unbounded unit. -/
def rightDerivedFunctorPlusInclusionUnit :
    HomotopyCategory.Plus.ι C ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Plus.Qh ⋙
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) := by
  let e : (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
        DerivedCategory.Plus.ι ≅
      HomotopyCategory.Plus.ι C ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft F.mapHomotopyCategoryPlus
        (DerivedCategory.Plus.QhCompιIsoιCompQh D) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight F.mapHomotopyCategoryPlusCompι DerivedCategory.Qh ≪≫
      Functor.associator _ _ _
  exact e.inv ≫ whiskerRight F.rightDerivedFunctorPlusUnith DerivedCategory.Plus.ι ≫
    (Functor.associator DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus
      DerivedCategory.Plus.ι).hom

/-- On a bounded-below homotopy complex, the inclusion unit is the image of
`F.rightDerivedFunctorPlusUnith` under the inclusion functor. -/
theorem rightDerivedFunctorPlusInclusionUnit_app (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusInclusionUnit.app K =
      (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) := by
  dsimp only [rightDerivedFunctorPlusInclusionUnit]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, DerivedCategory.Plus.QhCompιIsoιCompQh_inv_app,
    mapHomotopyCategoryPlusCompι_inv_app, Functor.map_id,
    Category.id_comp, Category.comp_id]
  have h := DerivedCategory.Qh.map_id (F.mapHomotopyCategoryPlus.obj K).obj
  have hi : DerivedCategory.Qh.map (𝟙 (F.mapHomotopyCategoryPlus.obj K).obj) ≫
      𝟙 (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K)).obj = 𝟙 _ :=
    (congrArg (fun f => f ≫
      𝟙 (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj K)).obj) h).trans
      (Category.id_comp _)
  exact (congrArg (fun f => f ≫ (DerivedCategory.Plus.ι (C := D)).map
    (F.rightDerivedFunctorPlusUnith.app K)) hi).trans (Category.id_comp _)

/-- Inclusion in the unbounded derived category preserves computation on bounded-below
injective models, so the included bounded-below functor is still a right derived functor. -/
instance rightDerivedFunctorPlusInclusion_isRightDerivedFunctor :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).IsRightDerivedFunctor
      F.rightDerivedFunctorPlusInclusionUnit (HomotopyCategory.Plus.quasiIso C) := by
  apply CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_of_isIso
    (HomotopyCategory.Plus.localizerMorphism_derives
      (HomotopyCategory.Plus.ι C ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)))
    F.rightDerivedFunctorPlusInclusionUnit
  intro I
  rw [rightDerivedFunctorPlusInclusionUnit_app]
  infer_instance

private theorem isKInjective_bounded_injective (I : HomotopyCategory.Plus C)
    [∀ n : ℤ, Injective (I.obj.as.X n)] : CochainComplex.IsKInjective I.obj.as := by
  obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff I.obj.as).1 I.property
  letI : CochainComplex.IsStrictlyGE I.obj.as n := hn
  exact CochainComplex.isKInjective_of_injective I.obj.as n

/-- Let `C` have enough injectives. If every cochain complex in `C` admits a quasi-isomorphism
to a K-injective complex (`hC`), and `RF` is a right derived functor of
`F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`, then `DerivedCategory.Plus.ι ⋙ RF`, with the unit
`F.rightDerivedFunctorRestrictionUnit RF α`, is a right derived functor of the restriction of
`F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` to the bounded-below homotopy
category, along `DerivedCategory.Plus.Qh` and with respect to quasi-isomorphisms. -/
theorem rightDerivedFunctorRestriction_isRightDerivedFunctor
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    (DerivedCategory.Plus.ι ⋙ RF).IsRightDerivedFunctor
      (F.rightDerivedFunctorRestrictionUnit RF α) (HomotopyCategory.Plus.quasiIso C) := by
  let T := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  letI : T.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
    T.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions hC
  apply (HomotopyCategory.Plus.localizerMorphism_derives
    (HomotopyCategory.Plus.ι C ⋙ T)).isRightDerivedFunctor_of_isIso
      (F.rightDerivedFunctorRestrictionUnit RF α)
  intro I
  let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  letI : CochainComplex.IsKInjective K.obj.as := isKInjective_bounded_injective K
  have h : IsIso (α.app ((HomotopyCategory.Plus.ι C).obj K)) :=
    T.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α K.obj.as
  simpa only [rightDerivedFunctorRestrictionUnit_app] using h

/-- Let C have enough injectives. If every cochain complex in C admits a
quasi-isomorphism to a K-injective complex (`hC`), and `RF` is a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along
`DerivedCategory.Qh` for quasi-isomorphisms, with unit `α`, then
`F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι` and `DerivedCategory.Plus.ι ⋙ RF`
are naturally isomorphic. Their universal units determine this natural isomorphism. -/
def rightDerivedFunctorPlusUnboundedIso
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ RF := by
  letI := F.rightDerivedFunctorRestriction_isRightDerivedFunctor hC RF α
  exact Functor.rightDerivedUnique _ _ F.rightDerivedFunctorPlusInclusionUnit
    (F.rightDerivedFunctorRestrictionUnit RF α) (HomotopyCategory.Plus.quasiIso C)

/-!
## Comparison under K-injective resolutions

The comparison and its unit, naturality and homology laws assume `hC`: every
cochain complex in C admits a quasi-isomorphism to a K-injective complex. The
unbounded functor RF is equipped with the stated universal unit α.
-/

section Comparison

variable
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

The comparison commutes with the universal units as natural transformations. -/
@[reassoc]
theorem rightDerivedFunctorPlusUnboundedIso_unit :
    F.rightDerivedFunctorPlusInclusionUnit ≫
      whiskerLeft DerivedCategory.Plus.Qh (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom =
    F.rightDerivedFunctorRestrictionUnit RF α := by
  letI := F.rightDerivedFunctorRestriction_isRightDerivedFunctor hC RF α
  simpa only [rightDerivedFunctorPlusUnboundedIso, rightDerivedUnique,
    rightDerivedNatIso, rightDerivedNatTrans, Iso.refl_hom, Category.id_comp] using
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).rightDerived_fac
      F.rightDerivedFunctorPlusInclusionUnit (HomotopyCategory.Plus.quasiIso C)
      (DerivedCategory.Plus.ι ⋙ RF) (F.rightDerivedFunctorRestrictionUnit RF α)

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

The component comparison carries the included bounded-below unit
`F.rightDerivedFunctorPlusUnith` to the unbounded unit at the same homotopy complex. -/
@[reassoc]
theorem rightDerivedFunctorPlusUnboundedIso_unit_app (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫
      (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
        (DerivedCategory.Plus.Qh.obj K) =
      α.app ((HomotopyCategory.Plus.ι C).obj K) := by
  have h := NatTrans.congr_app (F.rightDerivedFunctorPlusUnboundedIso_unit hC RF α) K
  simpa only [NatTrans.comp_app, whiskerLeft_app,
    rightDerivedFunctorPlusInclusionUnit_app, rightDerivedFunctorRestrictionUnit_app] using h

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

A map of bounded-below complexes, including a model augmentation, preserves the
unit factorization through the comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusUnboundedIso_map_unit
    {K I : HomotopyCategory.Plus C} (q : K ⟶ I) :
    (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
        (DerivedCategory.Plus.Qh.map q) ≫
      (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
        (DerivedCategory.Plus.Qh.obj I) =
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
        ((HomotopyCategory.Plus.ι C).map q) ≫
      α.app ((HomotopyCategory.Plus.ι C).obj I) := by
  have hn := (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom.naturality
    (DerivedCategory.Plus.Qh.map q)
  have hα := α.naturality ((HomotopyCategory.Plus.ι C).map q)
  simp only [Functor.comp_map] at hα
  have hu := F.rightDerivedFunctorPlusUnboundedIso_unit_app hC RF α K
  have htail := congrArg (fun z => z ≫
    (DerivedCategory.Plus.ι ⋙ RF).map (DerivedCategory.Plus.Qh.map q)) hu
  exact (congrArg (fun z =>
    (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫ z) hn).trans
      ((Category.assoc _ _ _).symm.trans (htail.trans hα.symm))

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

The comparison is the unique natural map commuting with its two units. -/
theorem rightDerivedFunctorPlusUnboundedIso_hom_unique
    (γ : F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.ι ⋙ RF)
    (hγ : F.rightDerivedFunctorPlusInclusionUnit ≫
      whiskerLeft DerivedCategory.Plus.Qh γ = F.rightDerivedFunctorRestrictionUnit RF α) :
    γ = (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).rightDerived_ext
    F.rightDerivedFunctorPlusInclusionUnit (HomotopyCategory.Plus.quasiIso C) _ γ _
    (hγ.trans (F.rightDerivedFunctorPlusUnboundedIso_unit hC RF α).symm)

/-- Let `C` have enough injectives. If every cochain complex in `C` admits a quasi-isomorphism
to a K-injective complex (`hC`), and `RF` is a right derived functor of
`F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`, then for every integer `n` the degree-`n` homology of
`F.rightDerivedFunctorPlus` is naturally isomorphic to the degree-`n` homology of
`DerivedCategory.Plus.ι ⋙ RF`. -/
def rightDerivedFunctorPlusUnboundedHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.ι ⋙ RF ⋙ DerivedCategory.homologyFunctor D n :=
  (Functor.associator F.rightDerivedFunctorPlus DerivedCategory.Plus.ι
    (DerivedCategory.homologyFunctor D n)).symm ≪≫
    isoWhiskerRight (F.rightDerivedFunctorPlusUnboundedIso hC RF α)
      (DerivedCategory.homologyFunctor D n) ≪≫
    Functor.associator DerivedCategory.Plus.ι RF (DerivedCategory.homologyFunctor D n)

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

The cochain unit `F.rightDerivedFunctorPlusUnit` from the termwise image to the
bounded-below derived model, followed by the comparison with the unbounded model. -/
def rightDerivedFunctorPlusToUnbounded :
    (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ RF) :=
  whiskerRight F.rightDerivedFunctorPlusUnit DerivedCategory.Plus.ι ≫
    (Functor.associator DerivedCategory.Plus.Q F.rightDerivedFunctorPlus
      DerivedCategory.Plus.ι).hom ≫
    whiskerLeft DerivedCategory.Plus.Q (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

The component of the termwise-to-unbounded comparison factors through
`F.rightDerivedFunctorPlusUnit` and the bounded-to-unbounded isomorphism. -/
theorem rightDerivedFunctorPlusToUnbounded_app (K : CochainComplex.Plus C) :
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K =
      (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnit.app K) ≫
        (F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app
          (DerivedCategory.Plus.Q.obj K) := by
  simp only [rightDerivedFunctorPlusToUnbounded, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app, Category.id_comp]

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

Maps of cochain complexes commute with the termwise-to-unbounded comparison. -/
@[reassoc]
theorem rightDerivedFunctorPlusToUnbounded_naturality
    {K L : CochainComplex.Plus C} (q : K ⟶ L) :
    ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι).map q ≫
        (F.rightDerivedFunctorPlusToUnbounded hC RF α).app L =
      (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K ≫
        (DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ RF)).map q :=
  (F.rightDerivedFunctorPlusToUnbounded hC RF α).naturality q

private theorem inclusion_quotientComparison_hom (K : CochainComplex.Plus C) :
    (DerivedCategory.Plus.ι (C := C)).map
        ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K) =
      (DerivedCategory.quotientCompQhIso C).hom.app K.obj := rfl

private theorem inclusion_quotientComparison_inv (K : CochainComplex.Plus D) :
    (DerivedCategory.Plus.ι (C := D)).map
        ((DerivedCategory.Plus.quotientCompQhIso D).inv.app K) =
      (DerivedCategory.quotientCompQhIso D).inv.app K.obj := rfl

private theorem inclusion_Qh_map {K L : HomotopyCategory.Plus D} (f : K ⟶ L) :
    (DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map f) =
      DerivedCategory.Qh.map ((HomotopyCategory.Plus.ι D).map f) := rfl

private theorem inclusion_quotientMap_inv (K : CochainComplex.Plus C) :
    (HomotopyCategory.Plus.ι D).map
        (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) =
      (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K.obj := rfl

private theorem comparison_fourFactors {E : Type*} [Category E]
    {a b c d e r s : E} (f : a ⟶ b) (g : b ⟶ c) (u : c ⟶ d) (q : d ⟶ e)
    (v : c ⟶ r) (j : d ⟶ r) (k : e ⟶ s) (t : r ⟶ s)
    (hn : q ≫ k = j ≫ t) (hu : u ≫ j = v) :
    (f ≫ g ≫ u ≫ q) ≫ k = f ≫ g ≫ v ≫ t := by
  simp only [Category.assoc]
  rw [hn, ← Category.assoc u j, hu]

/-- Let `C` and `D` be abelian categories with derived categories, with enough injectives in
`C`, and let `F : C ⥤ D` be additive. Assume every integer-indexed cochain complex in `C`
admits a quasi-isomorphism to a K-injective complex (`hC`). Let `RF` be a right derived functor
of `F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` along `DerivedCategory.Qh`
for quasi-isomorphisms, with unit `α`.

On a bounded-below cochain complex, the termwise comparison is the unbounded
unit transported through `DerivedCategory.quotientCompQhIso` and
`F.mapHomotopyCategoryFactors`. -/
theorem rightDerivedFunctorPlusToUnbounded_cochain_unit (K : CochainComplex.Plus C) :
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K.obj) ≫
        α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K.obj) ≫
        RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K.obj) := by
  let X := (HomotopyCategory.Plus.quotient C).obj K
  let Y := F.mapCochainComplexPlus.obj K
  let s := (DerivedCategory.Plus.quotientCompQhIso C).hom.app K
  let e := F.rightDerivedFunctorPlusUnboundedIso hC RF α
  have h₀ : F.rightDerivedFunctorPlusUnit.app K =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app Y ≫
        DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
        F.rightDerivedFunctorPlusUnith.app X ≫ F.rightDerivedFunctorPlus.map s := by
    simpa only [Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id] using F.rightDerivedFunctorPlusUnit_app K
  have h₁ : (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnit.app K) =
      (DerivedCategory.Plus.ι (C := D)).map
          ((DerivedCategory.Plus.quotientCompQhIso D).inv.app Y) ≫
        (DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map
          (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)) ≫
        (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app X) ≫
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map s := by
    have hmap : (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnit.app K) =
        (DerivedCategory.Plus.ι (C := D)).map
            ((DerivedCategory.Plus.quotientCompQhIso D).inv.app Y) ≫
          (DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map
            (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)) ≫
          (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app X) ≫
          (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlus.map s) := by
      simpa only [Functor.map_comp] using congrArg (DerivedCategory.Plus.ι (C := D)).map h₀
    have hs : (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlus.map s) =
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map s :=
      (Functor.comp_map F.rightDerivedFunctorPlus (DerivedCategory.Plus.ι (C := D)) s).symm
    exact hmap.trans (congrArg (fun f =>
      (DerivedCategory.Plus.ι (C := D)).map
          ((DerivedCategory.Plus.quotientCompQhIso D).inv.app Y) ≫
        (DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map
          (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)) ≫
        (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app X) ≫ f) hs)
  have hn := e.hom.naturality s
  have hu := F.rightDerivedFunctorPlusUnboundedIso_unit_app hC RF α X
  have hfactor := comparison_fourFactors
    ((DerivedCategory.Plus.ι (C := D)).map
      ((DerivedCategory.Plus.quotientCompQhIso D).inv.app Y))
    ((DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map
      (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)))
    ((DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app X))
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map s)
    (α.app ((HomotopyCategory.Plus.ι C).obj X))
    (e.hom.app (DerivedCategory.Plus.Qh.obj X))
    (e.hom.app (DerivedCategory.Plus.Q.obj K))
    ((DerivedCategory.Plus.ι ⋙ RF).map s) hn hu
  have ha := inclusion_quotientComparison_inv Y
  have hb := (inclusion_Qh_map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)).trans
    (congrArg DerivedCategory.Qh.map (inclusion_quotientMap_inv F K))
  have ht := congrArg RF.map (inclusion_quotientComparison_hom K)
  refine (F.rightDerivedFunctorPlusToUnbounded_app hC RF α K).trans ?_
  refine (congrArg (fun z => z ≫ e.hom.app (DerivedCategory.Plus.Q.obj K)) h₁).trans ?_
  refine hfactor.trans ?_
  refine (congrArg (fun z => z ≫
    (DerivedCategory.Plus.ι (C := D)).map (DerivedCategory.Plus.Qh.map
      (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)) ≫
    α.app ((HomotopyCategory.Plus.ι C).obj X) ≫
    (DerivedCategory.Plus.ι ⋙ RF).map s) ha).trans ?_
  refine (congrArg (fun z =>
    (DerivedCategory.quotientCompQhIso D).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫ z ≫
      α.app ((HomotopyCategory.Plus.ι C).obj X) ≫
      (DerivedCategory.Plus.ι ⋙ RF).map s) hb).trans ?_
  exact congrArg (fun z =>
    (DerivedCategory.quotientCompQhIso D).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
      DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K.obj) ≫
      α.app ((HomotopyCategory.Plus.ι C).obj X) ≫ z) ht

end Comparison

section Grothendieck

variable [IsGrothendieckAbelian.{w} C]

/-- In a Grothendieck abelian category with enough injectives, the total right derived functor
of the additive
functor `F` on the unbounded derived category, restricted to bounded-below complexes, is
naturally isomorphic to `F.rightDerivedFunctorPlus` after inclusion. Its unit compatibility
is the identity `rightDerivedFunctorPlusTotalIso_unit_app`. -/
def rightDerivedFunctorPlusTotalIso :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  F.rightDerivedFunctorPlusUnboundedIso
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))

/-- The canonical bounded-to-total comparison preserves the total-derived unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusTotalIso_unit_app (K : HomotopyCategory.Plus C) :
    (DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnith.app K) ≫
      F.rightDerivedFunctorPlusTotalIso.hom.app (DerivedCategory.Plus.Qh.obj K) =
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).app
        ((HomotopyCategory.Plus.ι C).obj K) :=
  F.rightDerivedFunctorPlusUnboundedIso_unit_app _ _ _ K

end Grothendieck

end CategoryTheory.Functor
