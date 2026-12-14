/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPage
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientPhase

/-!
# Actual coefficient maps in canonical ordinary product-total E2 readers

An arbitrary transformation between additive coefficient functors acts on
the original mapped bicomplex and its actual full spectral sequence. The
literal source-row resolution reader intertwines that map with the native
ordinary derived coefficient map, in every integer pair of degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailCoefficient
open scoped ZeroObject

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (X : GradedObject ℤ C)

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "rowD" i =>
  (HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Dᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Dᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))

variable (R : ∀ q : ℤ, ProjectiveResolution (op (X q)))
  (hR : ∀ q : ℤ, (R q).complex = (rowC q).obj P)
  (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "MF" => mapBicomplex F.op P
local notation "MG" => mapBicomplex G.op P
local notation "β" =>
  (NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex α.op (.down ℤ))
    (.down ℤ)).app P
local notation "ψ" i => (rowD i).map β
local notation "ψu" i => (HomologicalComplex.unopFunctor D (.down ℕ)).map (ψ i).op

/-- The same native source-row resolution reads the actual mapped-cell coefficient map. -/
@[reassoc]
theorem productTotalMappedCellDerivedRowIso_coefficient (q : ℤ) (p : ℕ) :
    homologyMap (ψ q) p ≫ (productTotalMappedCellDerivedRowIso P F X R hR s q p).hom =
      (productTotalMappedCellDerivedRowIso P G X R hR s q p).hom ≫
        (NatTrans.leftDerived α.op p).app (op (X q)) :=
  splitMappedHomologyRowNatDerivedIso_coefficient α.op s q (R q) (hR q) p

/-- Native unop retains the original coefficient map and the canonical row reader. -/
@[reassoc]
theorem productTotalMappedCellCohomologyDerivedRowIso_coefficient (q : ℤ) (p : ℕ) :
    homologyMap (ψu q) p ≫
        (productTotalMappedCellCohomologyDerivedRowIso P G X R hR s q p).hom =
      (productTotalMappedCellCohomologyDerivedRowIso P F X R hR s q p).hom ≫
        (NatTrans.leftDerived α.op p).unop.app (X q) := by
  let KF := (rowD q).obj MF
  let KG := (rowD q).obj MG
  let eF := productTotalMappedCellDerivedRowIso P F X R hR s q p
  let eG := productTotalMappedCellDerivedRowIso P G X R hR s q p
  have hrow := productTotalMappedCellDerivedRowIso_coefficient P X R hR s α q p
  have hinv : eG.inv ≫ homologyMap (ψ q) p =
      (NatTrans.leftDerived α.op p).app (op (X q)) ≫ eF.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun f => eG.inv ≫ f ≫ eF.inv) hrow
  have huinv := congrArg Quiver.Hom.unop hinv
  simp only [unop_comp] at huinv
  have hunop := congrArg Quiver.Hom.unop (homologyOp_hom_naturality (ψu q) p)
  simp only [unop_comp] at hunop
  have sU : CommSq (homologyUnop KF p).hom (homologyMap (ψu q) p)
      (homologyMap (ψ q) p).unop (homologyUnop KG p).hom := ⟨hunop⟩
  have sR : CommSq eF.inv.unop (homologyMap (ψ q) p).unop
      ((NatTrans.leftDerived α.op p).app (op (X q))).unop eG.inv.unop := ⟨huinv.symm⟩
  simpa only [productTotalMappedCellCohomologyDerivedRowIso, Iso.trans_hom,
    Iso.unop_hom, Iso.symm_hom] using (sU.horiz_comp sR).w.symm

variable [MF.HasTotal (.down ℤ)] [MG.HasTotal (.down ℤ)]

omit [HasInjectiveResolutions C] [HasProjectiveResolutions Cᵒᵖ] in
@[reassoc]
theorem productTotalSecondMappedCellRowNatIso_coefficient (q : ℤ) :
    restrictionMap (horizontalHomologyMap P α q) ComplexShape.embeddingUpNat ≫
        (productTotalSecondMappedCellRowNatIso MG q).hom =
      (productTotalSecondMappedCellRowNatIso MF q).hom ≫ ψu q := by
  ext r
  change (homologyMap
      (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map β).f (r : ℤ)) q).unop ≫
        𝟙 _ =
      𝟙 _ ≫ (homologyMap
        (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map β).f (r : ℤ)) q).unop
  simp only [Category.id_comp, Category.comp_id]

/-- The actual natural row computes the ordinary derived coefficient transformation. -/
@[reassoc]
theorem productTotalOrdinarySecondRowIso_coefficient (p : ℕ) (q : ℤ) :
    homologyMap (restrictionMap (horizontalHomologyMap P α q)
        ComplexShape.embeddingUpNat) p ≫ (productTotalOrdinarySecondRowIso P G X R hR s p q).hom =
      (productTotalOrdinarySecondRowIso P F X R hR s p q).hom ≫
        (NatTrans.rightDerived α p).app (X q) := by
  let aF := (homologyFunctor D (.up ℕ) p).map (productTotalSecondMappedCellRowNatIso MF q).hom
  let aG := (homologyFunctor D (.up ℕ) p).map (productTotalSecondMappedCellRowNatIso MG q).hom
  let bF := (productTotalMappedCellCohomologyDerivedRowIso P F X R hR s q p).hom
  let bG := (productTotalMappedCellCohomologyDerivedRowIso P G X R hR s q p).hom
  let cF := (F.rightDerivedOpIsoApp p (X q)).inv
  let cG := (G.rightDerivedOpIsoApp p (X q)).inv
  let λ := (NatTrans.leftDerived α.op p).unop.app (X q)
  let Hmap := homologyMap
    (restrictionMap (horizontalHomologyMap P α q) ComplexShape.embeddingUpNat) p
  let Nmap := homologyMap (ψu q) p
  have hA := congrArg (fun f => homologyMap f p)
    (productTotalSecondMappedCellRowNatIso_coefficient P α q)
  simp only [homologyMap_comp] at hA
  have hB := productTotalMappedCellCohomologyDerivedRowIso_coefficient P X R hR s α q p
  have hC : cF ≫ (NatTrans.rightDerived α p).app (X q) = λ ≫ cG := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using congrArg (fun f => cF ≫ f ≫ cG)
      (Functor.rightDerivedOpIsoApp_coefficient_naturality α p (X q))
  have sA : CommSq aF Hmap Nmap aG := ⟨hA.symm⟩
  have sB : CommSq bF Nmap λ bG := ⟨hB.symm⟩
  have sC : CommSq cF λ ((NatTrans.rightDerived α p).app (X q)) cG := ⟨hC⟩
  simpa only [productTotalOrdinarySecondRowIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using (sA.horiz_comp (sB.horiz_comp sC)).w.symm

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r))

/-- The SAME native second-page map is the ordinary derived coefficient map. -/
@[reassoc]
theorem productTotalOrdinarySecondE2Iso_coefficient (p : ℕ) (q : ℤ) :
    ((spectralSequenceMap P α).hom 2 (by omega)).f ((p : ℤ), q) ≫
        (productTotalOrdinarySecondE2Iso P G X R hR s hneg p q).hom =
      (productTotalOrdinarySecondE2Iso P F X R hR s hneg p q).hom ≫
        (NatTrans.rightDerived α p).app (X q) := by
  letI := productTotalSecondHomologyRow_supported MF
    (fun i r hr => F.op.map_isZero (hneg i r hr)) q
  letI := productTotalSecondHomologyRow_supported MG
    (fun i r hr => G.op.map_isZero (hneg i r hr)) q
  let aF := (MF.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q).hom
  let aG := (MG.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q).hom
  let bF := ((MF.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom
  let bG := ((MG.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom
  let cF := (productTotalOrdinarySecondRowIso P F X R hR s p q).hom
  let cG := (productTotalOrdinarySecondRowIso P G X R hR s p q).hom
  let pageMap := ((spectralSequenceMap P α).hom 2 (by omega)).f ((p : ℤ), q)
  let intMap := homologyMap (horizontalHomologyMap P α q) (p : ℤ)
  let natMap := homologyMap
    (restrictionMap (horizontalHomologyMap P α q) ComplexShape.embeddingUpNat) p
  have hA := secondPageHomologyResolution_naturality P α (p : ℤ) q
  have hB := nonnegativeIntNatHomologyIso_naturality (horizontalHomologyMap P α q) p
  have hC := productTotalOrdinarySecondRowIso_coefficient P X R hR s α p q
  have sA : CommSq aF pageMap intMap aG := ⟨hA.symm⟩
  have sB : CommSq bF intMap natMap bG := ⟨hB.symm⟩
  have sC : CommSq cF natMap ((NatTrans.rightDerived α p).app (X q)) cG := ⟨hC.symm⟩
  simpa only [productTotalOrdinarySecondE2Iso, productTotalSecondE2HomologyRowNatIso,
    Iso.trans_hom, Category.assoc] using (sA.horiz_comp (sB.horiz_comp sC)).w.symm

/-- The literal all-integer derived family has the original native second-page coefficient map. -/
@[reassoc]
theorem productTotalOrdinarySecondE2AllIntIso_coefficient (p q : ℤ) :
    ((spectralSequenceMap P α).hom 2 (by omega)).f (p, q) ≫
        (productTotalOrdinarySecondE2AllIntIso P G X R hR s hneg p q).hom =
      (productTotalOrdinarySecondE2AllIntIso P F X R hR s hneg p q).hom ≫
        NatTrans.rightDerivedSecondFamily α X (p, q) := by
  cases p with
  | ofNat p => exact productTotalOrdinarySecondE2Iso_coefficient P X R hR s α hneg p q
  | negSucc _ => exact (isZero_zero D).eq_of_tgt _ _

/-- The same coefficient square is a genuine square of native graded-object families. -/
@[reassoc]
theorem productTotalOrdinarySecondE2FamilyIso_coefficient :
    (forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))).map
        ((spectralSequenceMap P α).hom 2 (by omega)) ≫
        (productTotalOrdinarySecondE2FamilyIso P G X R hR s hneg).hom =
      (productTotalOrdinarySecondE2FamilyIso P F X R hR s hneg).hom ≫
        NatTrans.rightDerivedSecondFamily α X := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  exact productTotalOrdinarySecondE2AllIntIso_coefficient P X R hR s α hneg p q

end HomologicalComplex₂
