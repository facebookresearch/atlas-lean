/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedKInjectiveComparison

/-!
# The bounded right-derived functor and the canonical total right-derived functor

Let `F` be additive between abelian categories, with Grothendieck source. The native
bounded right-derived functor, followed by inclusion in the full derived target,
and the restriction of the existing canonical total right-derived functor are
right-derived functors of the same bounded homotopy functor. This is proved from
their actual units on bounded injective complexes. Native bounded injectivity
puts those same complexes in the K-injective model subcategory for the total
functor. Native uniqueness therefore gives a natural comparison preserving the
actual universal units.

For any `K.IsGE b`, the chosen native bounded resolution from the companion file
computes this comparison. The coefficient-complex map to the actual functorial
K-injective model is the homotopy equivalence constructed there. Its cohomology
map agrees with the natural derived comparison, and its mapped augmentation is
the original unit from termwise coefficients. The statements impose no exactness
condition on `F` and no supplied model-comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ LD
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "ηF" => HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit C Fh
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "PD" => (DerivedCategory.Plus.ι : DerivedCategory.Plus D ⥤ DerivedCategory D)
local notation "HC" => HomotopyCategory.Plus.ι C
local notation "HD" => HomotopyCategory.Plus.ι D
local notation "QC" => (DerivedCategory.Plus.Qh :
  HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Qh :
  HomotopyCategory.Plus D ⥤ DerivedCategory.Plus D)

private abbrev boundedRawFunctor : HomotopyCategory.Plus C ⥤ DerivedCategory D :=
  F.mapHomotopyCategoryPlus ⋙ (QD ⋙ PD)

private def boundedRawFunctorIso : boundedRawFunctor F ≅ HC ⋙ Fh :=
  isoWhiskerLeft F.mapHomotopyCategoryPlus
      (DerivedCategory.Plus.QhCompιIsoιCompQh D) ≪≫
    (associator F.mapHomotopyCategoryPlus HD LD).symm ≪≫
    isoWhiskerRight F.mapHomotopyCategoryPlusCompι LD ≪≫
    associator HC (F.mapHomotopyCategory (.up ℤ)) LD

/-- The native bounded right-derived functor, read in the full target derived category. -/
abbrev rightDerivedFunctorPlusIntoFull : DerivedCategory.Plus C ⥤ DerivedCategory D :=
  F.rightDerivedFunctorPlus ⋙ PD

/-- Restriction of the actual canonical total functor to the bounded derived source. -/
abbrev canonicalTotalRightDerivedOnPlus : DerivedCategory.Plus C ⥤ DerivedCategory D :=
  PC ⋙ RF

/-- The native bounded homotopy unit followed by target inclusion and reassociation. -/
def rightDerivedFunctorPlusIntoFullUnith :
    boundedRawFunctor F ⟶ QC ⋙ rightDerivedFunctorPlusIntoFull F :=
  (associator F.mapHomotopyCategoryPlus QD PD).inv ≫
    whiskerRight F.rightDerivedFunctorPlusUnith PD ≫
      (associator QC F.rightDerivedFunctorPlus PD).hom

/-- The actual total unit restricted to bounded homotopy objects, with native factors. -/
def canonicalTotalRightDerivedOnPlusUnith :
    boundedRawFunctor F ⟶ QC ⋙ canonicalTotalRightDerivedOnPlus F :=
  (boundedRawFunctorIso F).hom ≫ whiskerLeft HC ηF ≫
    (associator HC LC RF).inv ≫
      whiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C).inv RF ≫
        (associator QC PC RF).hom

private instance boundedInjectiveHomotopy_isKInjective
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I).obj.as).IsKInjective := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  obtain ⟨b, hb⟩ : CochainComplex.plus C J.obj.as := by
    rw [← HomotopyCategory.plus_quotient_obj_iff]
    exact J.property
  exact CochainComplex.isKInjective_of_injective J.obj.as b

private theorem canonicalTotalUnit_isIso_at_boundedInjectives
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso (ηF.app (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I).obj)) := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  let M : HomotopyCategory.KInjectiveResolution.Model C :=
    ⟨J.obj, CochainComplex.IsKInjective.rightOrthogonal J.obj.as⟩
  exact (HomotopyCategory.KInjectiveResolution.derives C Fh).
    isIso_of_isRightDerivedFunctor ηF M

private instance boundedIntoFull_isRightDerivedFunctor :
    (rightDerivedFunctorPlusIntoFull F).IsRightDerivedFunctor
      (rightDerivedFunctorPlusIntoFullUnith F) (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives (boundedRawFunctor F)).
    isRightDerivedFunctor_of_isIso (rightDerivedFunctorPlusIntoFullUnith F) (by
      intro I
      dsimp only [rightDerivedFunctorPlusIntoFullUnith, NatTrans.comp_app,
        whiskerRight_app, associator_inv_app, associator_hom_app]
      infer_instance)

private instance canonicalTotalOnPlus_isRightDerivedFunctor :
    (canonicalTotalRightDerivedOnPlus F).IsRightDerivedFunctor
      (canonicalTotalRightDerivedOnPlusUnith F) (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives (boundedRawFunctor F)).
    isRightDerivedFunctor_of_isIso (canonicalTotalRightDerivedOnPlusUnith F) (by
      intro I
      letI := canonicalTotalUnit_isIso_at_boundedInjectives F I
      dsimp only [canonicalTotalRightDerivedOnPlusUnith, NatTrans.comp_app,
        whiskerLeft_app, whiskerRight_app, associator_inv_app, associator_hom_app]
      infer_instance)

private theorem boundedRawFunctorIso_hom_app (K : HomotopyCategory.Plus C) :
    (boundedRawFunctorIso F).hom.app K = 𝟙 (Fh.obj K.obj) := by
  simp only [boundedRawFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app,
    DerivedCategory.Plus.QhCompιIsoιCompQh, F.mapHomotopyCategoryPlusCompι,
    Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.id_comp]


/-- The comparison retains the literal native bounded and total homotopy units. -/
@[reassoc]
theorem rightDerivedFunctorPlusTotalIso_unit
    (K : HomotopyCategory.Plus C) :
    (rightDerivedFunctorPlusIntoFullUnith F).app K ≫
        (rightDerivedFunctorPlusTotalIso F).hom.app (QC.obj K) =
      (canonicalTotalRightDerivedOnPlusUnith F).app K := by
  have h := F.rightDerivedFunctorPlusTotalIso_unit_app K
  simpa only [rightDerivedFunctorPlusIntoFullUnith, canonicalTotalRightDerivedOnPlusUnith,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, boundedRawFunctorIso_hom_app,
    DerivedCategory.Plus.QhCompιIsoιCompQh, Iso.refl_inv, NatTrans.id_app,
    Functor.map_id, Category.id_comp, Category.comp_id,
    HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit,
    HomotopyCategory.KInjectiveResolution.weakEquivalences] using h

/-- The comparison commutes with every bounded derived morphism, including roofs. -/
@[reassoc]
theorem rightDerivedFunctorPlusTotalIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    PD.map (F.rightDerivedFunctorPlus.map f) ≫ (rightDerivedFunctorPlusTotalIso F).hom.app L =
      (rightDerivedFunctorPlusTotalIso F).hom.app K ≫ RF.map (PC.map f) := by
  simpa only [rightDerivedFunctorPlusIntoFull, canonicalTotalRightDerivedOnPlus,
    Functor.comp_map] using (rightDerivedFunctorPlusTotalIso F).hom.naturality f

/-- On the original bounded homotopy object, the literal native unit becomes the total unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusTotalIso_nativeUnith (K : HomotopyCategory.Plus C) :
    PD.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (rightDerivedFunctorPlusTotalIso F).hom.app (QC.obj K) = ηF.app K.obj := by
  simpa only [rightDerivedFunctorPlusIntoFullUnith, canonicalTotalRightDerivedOnPlusUnith,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, boundedRawFunctorIso_hom_app,
    DerivedCategory.Plus.QhCompιIsoιCompQh, Iso.refl_inv, NatTrans.id_app,
    Functor.map_id, Category.id_comp, Category.comp_id] using
      rightDerivedFunctorPlusTotalIso_unit F K

/-- The actual canonical cochain unit, with the native quotient/localization factors. -/
def canonicalTotalRightDerivedComplexUnit (K : CochainComplex C ℤ) :
    DerivedCategory.Q.obj (Fc.obj K) ⟶ RF.obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso D).inv.app (Fc.obj K) ≫ ηF.app (qC.obj K) ≫
    RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K)

/-- The literal native cochain unit becomes the same canonical cochain unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusTotalIso_nativeCochainUnit (K : CochainComplex.Plus C) :
    PD.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        (rightDerivedFunctorPlusTotalIso F).hom.app (DerivedCategory.Plus.Q.obj K) =
      canonicalTotalRightDerivedComplexUnit F K.obj := by
  let c := (DerivedCategory.Plus.quotientCompQhIso C).hom.app K
  have hc : PD.map (F.rightDerivedFunctorPlus.map c) ≫
      (rightDerivedFunctorPlusTotalIso F).hom.app (DerivedCategory.Plus.Q.obj K) =
      (rightDerivedFunctorPlusTotalIso F).hom.app
        (QC.obj ((HomotopyCategory.Plus.quotient C).obj K)) ≫
        RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K.obj) := by
    simpa [c, DerivedCategory.Plus.quotientCompQhIso] using
      rightDerivedFunctorPlusTotalIso_naturality F c
  simp only [rightDerivedFunctorPlusUnit_app, Functor.map_comp, Category.assoc]
  rw [hc, rightDerivedFunctorPlusTotalIso_nativeUnith_assoc]
  simp [canonicalTotalRightDerivedComplexUnit,
    DerivedCategory.Plus.quotientCompQhIso,
    F.quotientCompMapHomotopyCategoryPlusIso, Functor.comp_map]

private theorem canonicalTotalOnPlusUnith_raw
    (K : HomotopyCategory.Plus C) :
    (boundedRawFunctorIso F).inv.app K ≫
        (canonicalTotalRightDerivedOnPlusUnith F).app K = ηF.app K.obj := by
  simp only [canonicalTotalRightDerivedOnPlusUnith, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_inv_app, associator_hom_app,
    DerivedCategory.Plus.QhCompιIsoιCompQh, Iso.refl_inv, NatTrans.id_app,
    RF.map_id, Category.comp_id, Iso.inv_hom_id_app_assoc]

/-- Cohomology comparison for the actual bounded and total derived functors. -/
def rightDerivedFunctorPlusTotalCohomologyIso (K : DerivedCategory.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ≅
      (DerivedCategory.homologyFunctor D n).obj (RF.obj K.obj) :=
  (DerivedCategory.homologyFunctor D n).mapIso ((rightDerivedFunctorPlusTotalIso F).app K)

@[reassoc]
theorem rightDerivedFunctorPlusTotalCohomologyIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        (rightDerivedFunctorPlusTotalCohomologyIso F L n).hom =
      (rightDerivedFunctorPlusTotalCohomologyIso F K n).hom ≫
        (DerivedCategory.homologyFunctor D n).map (RF.map (PC.map f)) := by
  simpa only [rightDerivedFunctorPlusTotalCohomologyIso, Functor.mapIso_hom,
    Functor.map_comp, DerivedCategory.Plus.homologyFunctor, Functor.comp_map] using
      congrArg (DerivedCategory.homologyFunctor D n).map
        (rightDerivedFunctorPlusTotalIso_naturality F f)

section ComplexModels

/-- A cohomologically bounded-below complex in the native bounded derived category.
No strict lower bound on the original terms is required. -/
def boundedComplexDerivedPlus (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    DerivedCategory.Plus C :=
  ⟨LC.obj (qC.obj K), ⟨b,
    DerivedCategory.TStructure.t.isGE_of_iso ((DerivedCategory.quotientCompQhIso C).symm.app K) b⟩⟩

/-- The actual localization of a map between cohomologically bounded complexes. -/
def boundedComplexDerivedPlusMap
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] :
    boundedComplexDerivedPlus K b ⟶ boundedComplexDerivedPlus L b' :=
  ObjectProperty.homMk (LC.map (qC.map f))

private def nativeBoundedModelHomotopyPlus (K : CochainComplex C ℤ) (b : ℤ) :
    HomotopyCategory.Plus C :=
  ⟨qC.obj (CochainComplex.nativeBoundedInjectiveModel K b), by
    rw [HomotopyCategory.plus_quotient_obj_iff]
    exact ⟨b, inferInstance⟩⟩

private def localizedBoundedModelUnit (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    boundedComplexDerivedPlus K b ≅ QC.obj (nativeBoundedModelHomotopyPlus K b) :=
  PC.preimageIso (Localization.isoOfHom LC (HomotopyCategory.quasiIso C (.up ℤ))
    (qC.map (CochainComplex.nativeBoundedInjectiveModelUnit K b))
    (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance))

private instance boundedUnit_isIso_at_nativeModel (K : CochainComplex C ℤ) (b : ℤ) :
    IsIso ((rightDerivedFunctorPlusIntoFullUnith F).app
      (nativeBoundedModelHomotopyPlus K b)) := by
  dsimp only [rightDerivedFunctorPlusIntoFullUnith, NatTrans.comp_app,
    whiskerRight_app, associator_inv_app, associator_hom_app]
  infer_instance

/-- The actual native bounded unit on the actual native bounded injective model. -/
def rightDerivedFunctorPlusBoundedModelIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    Fh.obj (qC.obj (CochainComplex.nativeBoundedInjectiveModel K b)) ≅
      (rightDerivedFunctorPlusIntoFull F).obj (boundedComplexDerivedPlus K b) :=
  ((boundedRawFunctorIso F).app (nativeBoundedModelHomotopyPlus K b)).symm ≪≫
    asIso ((rightDerivedFunctorPlusIntoFullUnith F).app
      (nativeBoundedModelHomotopyPlus K b)) ≪≫
      ((rightDerivedFunctorPlusIntoFull F).mapIso (localizedBoundedModelUnit K b)).symm

private theorem rightDerivedFunctorPlusBoundedModelIso_localized_unit
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    (rightDerivedFunctorPlusBoundedModelIso F K b).hom ≫
        (rightDerivedFunctorPlusIntoFull F).map (localizedBoundedModelUnit K b).hom =
      (boundedRawFunctorIso F).inv.app (nativeBoundedModelHomotopyPlus K b) ≫
        (rightDerivedFunctorPlusIntoFullUnith F).app (nativeBoundedModelHomotopyPlus K b) := by
  simp only [rightDerivedFunctorPlusBoundedModelIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_inv, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The natural derived comparison equals the actual bounded-model computation. -/
@[reassoc]
theorem rightDerivedFunctorPlusBoundedModelIso_total
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    (rightDerivedFunctorPlusBoundedModelIso F K b).hom ≫
        (rightDerivedFunctorPlusTotalIso F).hom.app (boundedComplexDerivedPlus K b) =
      (rightDerivedKInjectiveModelIso Fh LC RF ηF
        (CochainComplex.nativeBoundedInjectiveModelUnit K b)).hom := by
  let u := CochainComplex.nativeBoundedInjectiveModelUnit K b
  let i := nativeBoundedModelHomotopyPlus K b
  let e := localizedBoundedModelUnit K b
  let δ := rightDerivedFunctorPlusTotalIso F
  let Rb := rightDerivedFunctorPlusIntoFull F
  haveI : IsIso (LC.map (qC.map u)) := Localization.inverts LC
    (HomotopyCategory.quasiIso C (.up ℤ)) (qC.map u)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  have hδ : Rb.map e.hom ≫ δ.hom.app (QC.obj i) =
      δ.hom.app (boundedComplexDerivedPlus K b) ≫ RF.map (LC.map (qC.map u)) := by
    simpa only [canonicalTotalRightDerivedOnPlus, Functor.comp_map,
      e, localizedBoundedModelUnit, Functor.map_preimage] using δ.hom.naturality e.hom
  apply (cancel_mono (RF.map (LC.map (qC.map u)))).1
  rw [Category.assoc, rightDerivedKInjectiveModelIso_localized_unit]
  calc
    (rightDerivedFunctorPlusBoundedModelIso F K b).hom ≫
        (δ.hom.app (boundedComplexDerivedPlus K b) ≫ RF.map (LC.map (qC.map u))) =
      (rightDerivedFunctorPlusBoundedModelIso F K b).hom ≫
        (Rb.map e.hom ≫ δ.hom.app (QC.obj i)) := congrArg
          (fun t ↦ (rightDerivedFunctorPlusBoundedModelIso F K b).hom ≫ t) hδ.symm
    _ = (boundedRawFunctorIso F).inv.app i ≫
        (rightDerivedFunctorPlusIntoFullUnith F).app i ≫ δ.hom.app (QC.obj i) := by
      rw [← Category.assoc, rightDerivedFunctorPlusBoundedModelIso_localized_unit]
    _ = (boundedRawFunctorIso F).inv.app i ≫
        (canonicalTotalRightDerivedOnPlusUnith F).app i := by
      rw [Category.assoc, rightDerivedFunctorPlusTotalIso_unit]
    _ = ηF.app (qC.obj (CochainComplex.nativeBoundedInjectiveModel K b)) :=
      canonicalTotalOnPlusUnith_raw F i

/-- Cohomology of the actual coefficient complex computes the native bounded functor. -/
def rightDerivedFunctorPlusBoundedModelCohomologyIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Fc.obj (CochainComplex.nativeBoundedInjectiveModel K b)).homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (boundedComplexDerivedPlus K b)) :=
  ((canonicalDerivedCoefficientCohomologyFactors F n).app
      (CochainComplex.nativeBoundedInjectiveModel K b)).symm ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso (rightDerivedFunctorPlusBoundedModelIso F K b)

/-- The actual bounded computation followed by the comparison is the same total model chart. -/
theorem rightDerivedFunctorPlusBoundedModelCohomologyIso_total
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    rightDerivedFunctorPlusBoundedModelCohomologyIso F K b n ≪≫
        rightDerivedFunctorPlusTotalCohomologyIso F (boundedComplexDerivedPlus K b) n =
      canonicalRightDerivedCoefficientModelCohomologyIso F
        (CochainComplex.nativeBoundedInjectiveModelUnit K b) n := by
  apply Iso.ext
  dsimp only [rightDerivedFunctorPlusBoundedModelCohomologyIso,
    rightDerivedFunctorPlusTotalCohomologyIso, canonicalRightDerivedCoefficientModelCohomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← (DerivedCategory.homologyFunctor D n).map_comp,
    rightDerivedFunctorPlusBoundedModelIso_total]

/-- The literal coefficient map between native models reads the bounded derived input map. -/
@[reassoc]
theorem rightDerivedFunctorPlusBoundedModelCohomologyIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap
        (Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b')) n ≫
        (rightDerivedFunctorPlusBoundedModelCohomologyIso F L b' n).hom =
      (rightDerivedFunctorPlusBoundedModelCohomologyIso F K b n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (boundedComplexDerivedPlusMap f b b')) := by
  let δL := rightDerivedFunctorPlusTotalCohomologyIso F (boundedComplexDerivedPlus L b') n
  have eK := congrArg Iso.hom (rightDerivedFunctorPlusBoundedModelCohomologyIso_total F K b n)
  have eL := congrArg Iso.hom (rightDerivedFunctorPlusBoundedModelCohomologyIso_total F L b' n)
  dsimp only [Iso.trans_hom] at eK eL
  have h := canonicalRightDerivedCoefficientModelCohomologyIso_naturality_of_homotopy F f
    (CochainComplex.nativeBoundedInjectiveModelMap f b b')
    (CochainComplex.nativeBoundedInjectiveModelUnit K b)
    (CochainComplex.nativeBoundedInjectiveModelUnit L b')
    (CochainComplex.nativeBoundedInjectiveModelMap_unitHomotopy f b b') n
  apply (cancel_mono δL.hom).1
  calc
    _ = (canonicalRightDerivedCoefficientModelCohomologyIso F
        (CochainComplex.nativeBoundedInjectiveModelUnit K b) n).hom ≫
        (DerivedCategory.homologyFunctor D n).map (RF.map (LC.map (qC.map f))) := by
      rw [Category.assoc, eL, h]
    _ = _ := by
      rw [Category.assoc, rightDerivedFunctorPlusTotalCohomologyIso_naturality,
        ← Category.assoc, eK]

/-- The literal termwise-coefficient map followed by the actual native bounded unit chart. -/
def rightDerivedFunctorPlusBoundedComplexCohomologyUnit
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Fc.obj K).homology n ⟶ (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj (boundedComplexDerivedPlus K b)) :=
  HomologicalComplex.homologyMap (Fc.map (CochainComplex.nativeBoundedInjectiveModelUnit K b)) n ≫
    (rightDerivedFunctorPlusBoundedModelCohomologyIso F K b n).hom

/-- Cohomology of the literal native unit on the original bounded complex. -/
def rightDerivedFunctorPlusNativeCohomologyUnit (K : CochainComplex.Plus C) (n : ℤ) :
    (Fc.obj K.obj).homology n ⟶ (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj (QC.obj ((HomotopyCategory.Plus.quotient C).obj K))) :=
  (canonicalDerivedCoefficientCohomologyFactors F n).inv.app K.obj ≫
    (DerivedCategory.homologyFunctor D n).map (PD.map
      (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K)))

private theorem rightDerivedFunctorPlusNativeCohomologyUnit_total
    (K : CochainComplex.Plus C) (n : ℤ) :
    rightDerivedFunctorPlusNativeCohomologyUnit F K n ≫
        (rightDerivedFunctorPlusTotalCohomologyIso F
          (QC.obj ((HomotopyCategory.Plus.quotient C).obj K)) n).hom =
      canonicalDerivedCoefficientCohomologyUnit F K.obj n := by
  dsimp only [rightDerivedFunctorPlusNativeCohomologyUnit,
    rightDerivedFunctorPlusTotalCohomologyIso, canonicalDerivedCoefficientCohomologyUnit,
    Functor.mapIso_hom]
  rw [Category.assoc, ← (DerivedCategory.homologyFunctor D n).map_comp,
    rightDerivedFunctorPlusTotalIso_nativeUnith]

/-- The comparison preserves the original unit from termwise coefficients, literally. -/
@[reassoc]
theorem rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    rightDerivedFunctorPlusBoundedComplexCohomologyUnit F K b n ≫
        (rightDerivedFunctorPlusTotalCohomologyIso F (boundedComplexDerivedPlus K b) n).hom =
      canonicalDerivedCoefficientCohomologyUnit F K n := by
  have he := congrArg Iso.hom
    (rightDerivedFunctorPlusBoundedModelCohomologyIso_total F K b n)
  dsimp only [Iso.trans_hom] at he
  dsimp only [rightDerivedFunctorPlusBoundedComplexCohomologyUnit]
  rw [Category.assoc, he]
  exact canonicalRightDerivedCoefficientModelCohomologyIso_unit F
    (CochainComplex.nativeBoundedInjectiveModelUnit K b) n

/-- The resolution-defined termwise unit equals the literal native bounded unit. -/
theorem rightDerivedFunctorPlusBoundedComplexCohomologyUnit_eq_native
    (K : CochainComplex.Plus C) (b : ℤ) [K.obj.IsGE b] (n : ℤ) :
    rightDerivedFunctorPlusBoundedComplexCohomologyUnit F K.obj b n =
      rightDerivedFunctorPlusNativeCohomologyUnit F K n := by
  apply (cancel_mono (rightDerivedFunctorPlusTotalCohomologyIso F
    (boundedComplexDerivedPlus K.obj b) n).hom).1
  rw [rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total]
  exact (rightDerivedFunctorPlusNativeCohomologyUnit_total F K n).symm

/-- The literal bounded unit commutes with the original coefficient and derived input maps. -/
@[reassoc]
theorem rightDerivedFunctorPlusBoundedComplexCohomologyUnit_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map f) n ≫
        rightDerivedFunctorPlusBoundedComplexCohomologyUnit F L b' n =
      rightDerivedFunctorPlusBoundedComplexCohomologyUnit F K b n ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (boundedComplexDerivedPlusMap f b b')) := by
  let h := CochainComplex.nativeBoundedInjectiveModelMap_unitHomotopy f b b'
  dsimp only [rightDerivedFunctorPlusBoundedComplexCohomologyUnit]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Fc.map_comp,
    ← (F.mapHomotopy h).homologyMap_eq n, Fc.map_comp,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    rightDerivedFunctorPlusBoundedModelCohomologyIso_naturality, ← Category.assoc]

/-- The actual factory chart reads the coefficient homotopy equivalence. -/
theorem rightDerivedFunctorPlusBoundedModelCohomologyIso_factory
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    rightDerivedFunctorPlusBoundedModelCohomologyIso F K b n ≪≫
        rightDerivedFunctorPlusTotalCohomologyIso F (boundedComplexDerivedPlus K b) n =
      CochainComplex.nativeBoundedToFunctorialCoefficientHomologyIso F K b n ≪≫
        canonicalRightDerivedCoefficientModelCohomologyIso F
          ((CochainComplex.kInjectiveResolutionInclusion C).app K) n := by
  rw [rightDerivedFunctorPlusBoundedModelCohomologyIso_total]
  apply Iso.ext
  let h := CochainComplex.nativeBoundedToFunctorialKInjective_unitHomotopy K b
  have hn := canonicalRightDerivedCoefficientModelCohomologyIso_naturality_of_homotopy F
    (𝟙 K) (CochainComplex.nativeBoundedToFunctorialKInjective K b)
    (CochainComplex.nativeBoundedInjectiveModelUnit K b)
    ((CochainComplex.kInjectiveResolutionInclusion C).app K)
    (by simpa only [Category.id_comp] using h) n
  simpa only [Functor.map_id, Category.comp_id,
    CochainComplex.nativeBoundedToFunctorialCoefficientHomologyIso, asIso_hom,
    Iso.trans_hom] using hn.symm

end ComplexModels

end CategoryTheory.Functor
