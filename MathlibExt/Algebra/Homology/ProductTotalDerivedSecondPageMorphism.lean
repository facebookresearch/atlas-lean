/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPage
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexPhase

/-!
# Augmentation-compatible row morphisms and the actual ordinary E2 map

An actual source bicomplex map and a map of object families give their native
row-resolution morphisms when the original degree-zero augmentations commute.
The canonical ordinary reader then intertwines the original full sequence
map with the native derived object-family map. No E2 square or comparison Iso
is a hypothesis, and no replacement resolution or sequence is constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailComplexMorphism
open scoped ZeroObject

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (PA PB : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (X Y : GradedObject ℤ C)

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "rowD" i =>
  (HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Dᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Dᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))

variable (RA : ∀ q : ℤ, ProjectiveResolution (op (X q)))
  (RB : ∀ q : ℤ, ProjectiveResolution (op (Y q)))
  (hRA : ∀ q : ℤ, (RA q).complex = (rowC q).obj PA)
  (hRB : ∀ q : ℤ, (RB q).complex = (rowC q).obj PB)
  (sA : ∀ r : ℕ, Splitting (PA.flip.X (r : ℤ)))
  (sB : ∀ r : ℕ, Splitting (PB.flip.X (r : ℤ)))
  (f : X ⟶ Y) (w : PB ⟶ PA)
  (hπ : ∀ q : ℤ,
    ((eqToIso (hRB q)).hom ≫ (rowC q).map w ≫ (eqToIso (hRA q)).inv).f 0 ≫ (RA q).π.f 0 =
      (RB q).π.f 0 ≫ (f q).op)
  (F : C ⥤ D) [F.Additive]

local notation "MA" => mapBicomplex F.op PA
local notation "MB" => mapBicomplex F.op PB
local notation "Mw" =>
  ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w
local notation "ψ" i => (rowD i).map Mw
local notation "ψu" i => (HomologicalComplex.unopFunctor D (.down ℕ)).map (ψ i).op

/-- The actual degree-zero augmentation equation gives the native row-derived map. -/
include hπ in
@[reassoc]
theorem productTotalMappedCellDerivedRowIso_morphism (q : ℤ) (p : ℕ) :
    homologyMap (ψ q) p ≫ (productTotalMappedCellDerivedRowIso PA F X RA hRA sA q p).hom =
      (productTotalMappedCellDerivedRowIso PB F Y RB hRB sB q p).hom ≫
        (F.op.leftDerived p).map (f q).op :=
  splitMappedHomologyRowNatDerivedIso_naturality (F := F.op) sB sA w q
    (RB q) (RA q) (hRB q) (hRA q) (f q).op (hπ q) p

/-- Native unop retains the same actual row map and derived object-family morphism. -/
include hπ in
@[reassoc]
theorem productTotalMappedCellCohomologyDerivedRowIso_morphism (q : ℤ) (p : ℕ) :
    homologyMap (ψu q) p ≫
        (productTotalMappedCellCohomologyDerivedRowIso PB F Y RB hRB sB q p).hom =
      (productTotalMappedCellCohomologyDerivedRowIso PA F X RA hRA sA q p).hom ≫
        ((F.op.leftDerived p).map (f q).op).unop := by
  let KA := (rowD q).obj MA
  let KB := (rowD q).obj MB
  let eA := productTotalMappedCellDerivedRowIso PA F X RA hRA sA q p
  let eB := productTotalMappedCellDerivedRowIso PB F Y RB hRB sB q p
  have hrow := productTotalMappedCellDerivedRowIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ F q p
  have hinv : eB.inv ≫ homologyMap (ψ q) p = (F.op.leftDerived p).map (f q).op ≫ eA.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun g => eB.inv ≫ g ≫ eA.inv) hrow
  have huinv := congrArg Quiver.Hom.unop hinv
  simp only [unop_comp] at huinv
  have hunop := congrArg Quiver.Hom.unop (homologyOp_hom_naturality (ψu q) p)
  simp only [unop_comp] at hunop
  have sU : CommSq (homologyUnop KA p).hom (homologyMap (ψu q) p)
      (homologyMap (ψ q) p).unop (homologyUnop KB p).hom := ⟨hunop⟩
  have sR : CommSq eA.inv.unop (homologyMap (ψ q) p).unop
      ((F.op.leftDerived p).map (f q).op).unop eB.inv.unop := ⟨huinv.symm⟩
  simpa only [productTotalMappedCellCohomologyDerivedRowIso, Iso.trans_hom,
    Iso.unop_hom, Iso.symm_hom] using (sU.horiz_comp sR).w.symm

variable [MA.HasTotal (.down ℤ)] [MB.HasTotal (.down ℤ)]

omit [HasInjectiveResolutions C] [HasProjectiveResolutions Cᵒᵖ] in
@[reassoc]
theorem productTotalSecondMappedCellRowNatIso_morphism (q : ℤ) :
    restrictionMap (horizontalComplexMap Mw q) ComplexShape.embeddingUpNat ≫
        (productTotalSecondMappedCellRowNatIso MB q).hom =
      (productTotalSecondMappedCellRowNatIso MA q).hom ≫ ψu q := by
  ext r
  change (homologyMap
      (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map Mw).f (r : ℤ)) q).unop ≫
        𝟙 _ =
      𝟙 _ ≫ (homologyMap
        (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map Mw).f (r : ℤ)) q).unop
  simp only [Category.id_comp, Category.comp_id]

/-- The canonical ordinary row reader computes the native derived object-family map. -/
include hπ in
@[reassoc]
theorem productTotalOrdinarySecondRowIso_morphism (p : ℕ) (q : ℤ) :
    homologyMap (restrictionMap (horizontalComplexMap Mw q) ComplexShape.embeddingUpNat) p ≫
        (productTotalOrdinarySecondRowIso PB F Y RB hRB sB p q).hom =
      (productTotalOrdinarySecondRowIso PA F X RA hRA sA p q).hom ≫
        (F.rightDerived p).map (f q) := by
  let aA := (homologyFunctor D (.up ℕ) p).map (productTotalSecondMappedCellRowNatIso MA q).hom
  let aB := (homologyFunctor D (.up ℕ) p).map (productTotalSecondMappedCellRowNatIso MB q).hom
  let bA := (productTotalMappedCellCohomologyDerivedRowIso PA F X RA hRA sA q p).hom
  let bB := (productTotalMappedCellCohomologyDerivedRowIso PB F Y RB hRB sB q p).hom
  let cA := (F.rightDerivedOpIsoApp p (X q)).inv
  let cB := (F.rightDerivedOpIsoApp p (Y q)).inv
  let λ := ((F.op.leftDerived p).map (f q).op).unop
  let Hmap := homologyMap
    (restrictionMap (horizontalComplexMap Mw q) ComplexShape.embeddingUpNat) p
  let Nmap := homologyMap (ψu q) p
  let Rmap := (F.rightDerived p).map (f q)
  have hA := congrArg (fun g => homologyMap g p)
    (productTotalSecondMappedCellRowNatIso_morphism PA PB w F q)
  simp only [homologyMap_comp] at hA
  have hB := productTotalMappedCellCohomologyDerivedRowIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ F q p
  have hC : cA ≫ Rmap = λ ≫ cB := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun g => cA ≫ g ≫ cB)
      (F.rightDerivedOpIsoApp_naturality p (f q))
  have sA' : CommSq aA Hmap Nmap aB := ⟨hA.symm⟩
  have sB' : CommSq bA Nmap λ bB := ⟨hB.symm⟩
  have sC : CommSq cA λ Rmap cB := ⟨hC⟩
  simpa only [productTotalOrdinarySecondRowIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using (sA'.horiz_comp (sB'.horiz_comp sC)).w.symm

variable (hnegA : ∀ i r : ℤ, r < 0 → IsZero ((PA.X i).X r))
  (hnegB : ∀ i r : ℤ, r < 0 → IsZero ((PB.X i).X r))

/-- The SAME native second-page map is the ordinary derived object-family map. -/
include hπ in
@[reassoc]
theorem productTotalOrdinarySecondE2Iso_morphism (p : ℕ) (q : ℤ) :
    ((spectralSequenceHom Mw).hom 2 (by omega)).f ((p : ℤ), q) ≫
        (productTotalOrdinarySecondE2Iso PB F Y RB hRB sB hnegB p q).hom =
      (productTotalOrdinarySecondE2Iso PA F X RA hRA sA hnegA p q).hom ≫
        (F.rightDerived p).map (f q) := by
  letI := productTotalSecondHomologyRow_supported MA
    (fun i r hr => F.op.map_isZero (hnegA i r hr)) q
  letI := productTotalSecondHomologyRow_supported MB
    (fun i r hr => F.op.map_isZero (hnegB i r hr)) q
  let aA := (MA.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q).hom
  let aB := (MB.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q).hom
  let bA := ((MA.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom
  let bB := ((MB.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom
  let cA := (productTotalOrdinarySecondRowIso PA F X RA hRA sA p q).hom
  let cB := (productTotalOrdinarySecondRowIso PB F Y RB hRB sB p q).hom
  let pageMap := ((spectralSequenceHom Mw).hom 2 (by omega)).f ((p : ℤ), q)
  let intMap := homologyMap (horizontalComplexMap Mw q) (p : ℤ)
  let natMap := homologyMap
    (restrictionMap (horizontalComplexMap Mw q) ComplexShape.embeddingUpNat) p
  have hA := secondPageHomologyResolution_complexMap Mw (p : ℤ) q
  have hB := nonnegativeIntNatHomologyIso_naturality (horizontalComplexMap Mw q) p
  have hC := productTotalOrdinarySecondRowIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ F p q
  have sA' : CommSq aA pageMap intMap aB := ⟨hA.symm⟩
  have sB' : CommSq bA intMap natMap bB := ⟨hB.symm⟩
  have sC : CommSq cA natMap ((F.rightDerived p).map (f q)) cB := ⟨hC.symm⟩
  simpa only [productTotalOrdinarySecondE2Iso, productTotalSecondE2HomologyRowNatIso,
    Iso.trans_hom, Category.assoc] using (sA'.horiz_comp (sB'.horiz_comp sC)).w.symm

/-- The actual original sequence map preserves the full integer ordinary derived family. -/
include hπ in
@[reassoc]
theorem productTotalOrdinarySecondE2AllIntIso_morphism (p q : ℤ) :
    ((spectralSequenceHom Mw).hom 2 (by omega)).f (p, q) ≫
        (productTotalOrdinarySecondE2AllIntIso PB F Y RB hRB sB hnegB p q).hom =
      (productTotalOrdinarySecondE2AllIntIso PA F X RA hRA sA hnegA p q).hom ≫
        F.rightDerivedSecondFamilyMap f (p, q) := by
  cases p with
  | ofNat p => exact productTotalOrdinarySecondE2Iso_morphism
      PA PB X Y RA RB hRA hRB sA sB f w hπ F hnegA hnegB p q
  | negSucc _ => exact (isZero_zero D).eq_of_tgt _ _

/-- Native forgetting of page differentials gives the same naturality square of graded families. -/
include hπ in
@[reassoc]
theorem productTotalOrdinarySecondE2FamilyIso_morphism :
    (forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))).map
        ((spectralSequenceHom Mw).hom 2 (by omega)) ≫
        (productTotalOrdinarySecondE2FamilyIso PB F Y RB hRB sB hnegB).hom =
      (productTotalOrdinarySecondE2FamilyIso PA F X RA hRA sA hnegA).hom ≫
        F.rightDerivedSecondFamilyMap f := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  exact productTotalOrdinarySecondE2AllIntIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ F hnegA hnegB p q

end HomologicalComplex₂
