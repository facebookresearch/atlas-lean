/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Actual CE complex maps on the stored homology resolution

The given CE lift induces the original horizontal-homology row map. Its
coefficient comparison is natural by the actual row splittings, and its
stored-resolution comparison is natural through the original complex
equalities. Native right-derived computing squares then give the standard
map on `RᵖF(HᑫA)` in every natural degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A B : CochainComplex C ℤ} (QA : InjectiveCartanEilenbergResolutionInt A)
  (QB : InjectiveCartanEilenbergResolutionInt B) (f : A ⟶ B)
  (w : QB.bicomplex ⟶ QA.bicomplex)
  (hw : colZeroMap w ≫ QA.aug = QB.aug ≫
    (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
  (F : C ⥤ D) [F.Additive]

local notation "g" => (HomologicalComplex.opFunctor C (.up ℤ)).map f.op
local notation "KF" => F.op.mapBicomplexInt QA.bicomplex
local notation "LF" => F.op.mapBicomplexInt QB.bicomplex

/-- The actual mapped bicomplex lift induces the unop homology-resolution complex map. -/
def secondFamilyHorizontalComplexMap (q : ℤ) : KF.dualResolutionHorizontalHomologyComplex q ⟶
    LF.dualResolutionHorizontalHomologyComplex q :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (verticalHomologyComplexMapOfShapes
      ((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map
        (F.op.mapBicomplexIntFunctor.map w)) q).op

/-- The same actual row map restricts to the native nonnegative resolution indices. -/
def secondFamilyNatComplexMap (q : ℤ) : QA.secondFamilyNatHomologyRow F q ⟶
    QB.secondFamilyNatHomologyRow F q :=
  (ComplexShape.embeddingUpNat.restrictionFunctor D).map
    (secondFamilyHorizontalComplexMap QA QB w F q)

/-- The coefficient row chart preserves the actual complex lift,
independent of chosen splittings. -/
@[reassoc]
theorem secondFamilyNatCoefficientRowIso_complexMap (q : ℤ) :
    secondFamilyNatComplexMap QA QB w F q ≫ (QB.secondFamilyNatCoefficientRowIso F q).hom =
      (QA.secondFamilyNatCoefficientRowIso F q).hom ≫
        (F.mapHomologicalComplex (.up ℕ)).map
          ((HomologicalComplex.unopFunctor C (.down ℕ)).map (QB.homologyComplexMap QA w q).op) := by
  apply HomologicalComplex.hom_ext
  intro r
  let ρ := ((HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ)).map w).f (r : ℤ)
  let eB := QB.rowMainCoefficientHomologyIso F.op (r : ℤ) q
  let eA := QA.rowMainCoefficientHomologyIso F.op (r : ℤ) q
  have hn := HomologicalComplex.Splitting.mapHomologyIso_naturality
    (QB.rowMainSplitting (r : ℤ)) (QA.rowMainSplitting (r : ℤ)) ρ F.op q
  change homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map ρ) q ≫ eA.hom =
    eB.hom ≫ F.op.map (homologyMap ρ q) at hn
  have hi : eB.inv ≫ homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map ρ) q =
      F.op.map (homologyMap ρ q) ≫ eA.inv := by
    apply (cancel_mono eA.hom).1
    rw [Category.assoc, hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (homologyMap ((F.op.mapHomologicalComplex (.down ℤ)).map ρ) q).unop ≫ eB.inv.unop =
    eA.inv.unop ≫ (F.op.map (homologyMap ρ q)).unop
  simpa only [CategoryTheory.unop_comp] using congrArg Quiver.Hom.unop hi

private theorem unopStoredIso_square
    {RA RB HA HB : ChainComplex Cᵒᵖ ℕ} (ha : RA = HA) (hb : RB = HB) (v : HB ⟶ HA) :
    (HomologicalComplex.unopFunctor C (.down ℕ)).map v.op ≫
        (eqToIso (congrArg (fun X : ChainComplex Cᵒᵖ ℕ => X.unop) hb.symm)).hom =
      (eqToIso (congrArg (fun X : ChainComplex Cᵒᵖ ℕ => X.unop) ha.symm)).hom ≫
        (HomologicalComplex.unopFunctor C (.down ℕ)).map
          (eqToHom hb ≫ v ≫ eqToHom ha.symm).op := by
  cases ha
  cases hb
  simp only [eqToHom_refl, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- The actual CE lift gives the coefficient image of the same stored native injective map. -/
def secondFamilyInjectiveComplexMap (q : ℤ) :
    (F.mapHomologicalComplex (.up ℕ)).obj (QA.homologyInjectiveResolution q).cocomplex ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj (QB.homologyInjectiveResolution q).cocomplex :=
  (F.mapHomologicalComplex (.up ℕ)).map (QB.homologyInjectiveResolutionHom QA g w hw q).hom

/-- The row comparison retains the actual stored-resolution map and augmentation ties. -/
@[reassoc]
theorem secondFamilyNatRowInjectiveIso_complexMap (q : ℤ) :
    secondFamilyNatComplexMap QA QB w F q ≫ (QB.secondFamilyNatRowInjectiveIso F q).hom =
      (QA.secondFamilyNatRowInjectiveIso F q).hom ≫
        secondFamilyInjectiveComplexMap QA QB f w hw F q := by
  have h := unopStoredIso_square (QA.homologyResolution_complex q)
    (QB.homologyResolution_complex q) (QB.homologyComplexMap QA w q)
  change (HomologicalComplex.unopFunctor C (.down ℕ)).map (QB.homologyComplexMap QA w q).op ≫
      (QB.homologyResolutionUnopComplexIso q).hom =
    (QA.homologyResolutionUnopComplexIso q).hom ≫
      (QB.homologyInjectiveResolutionHom QA g w hw q).hom at h
  dsimp only [secondFamilyNatRowInjectiveIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, secondFamilyNatCoefficientRowIso_complexMap QA QB w F q,
    Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc]

variable [HasInjectiveResolutions C]

/-- Native right-derived functoriality computes the actual stored injective-resolution map. -/
@[reassoc]
theorem secondFamilyInjectiveComplexMap_computes (p : ℕ) (q : ℤ) :
    homologyMap (secondFamilyInjectiveComplexMap QA QB f w hw F q) p ≫
        ((QB.homologyInjectiveResolution q).isoRightDerivedObj F p).inv =
      ((QA.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
        (F.rightDerived p).map (homologyMap g q).unop := by
  let h := QB.homologyInjectiveResolutionHom QA g w hw q
  exact InjectiveResolution.isoRightDerivedObj_inv_naturality (homologyMap g q).unop
    (QA.homologyInjectiveResolution q) (QB.homologyInjectiveResolution q) h.hom
    h.ι_f_zero_comp_hom_f_zero F p |>.symm

private theorem homologyLabel_naturality (q : ℤ) :
    (homologyMap g q).unop ≫ ((B.homologyOp q).unop.symm).hom =
      ((A.homologyOp q).unop.symm).hom ≫ homologyMap f q := by
  apply (cancel_mono ((B.homologyOp q).unop.symm).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality f q)
  have h' : ((A.homologyOp q).unop.symm).inv ≫ (homologyMap g q).unop =
      homologyMap f q ≫ ((B.homologyOp q).unop.symm).inv := by
    simpa only [CategoryTheory.unop_comp, Quiver.Hom.unop_op] using h
  rw [← h', ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The native Nat-row homology map computes the STANDARD R^pF(H^q f) map in every degree. -/
@[reassoc]
theorem secondFamilyNatRowDerived_complexMap (p : ℕ) (q : ℤ) :
    homologyMap (secondFamilyNatComplexMap QA QB w F q) p ≫
        homologyMap (QB.secondFamilyNatRowInjectiveIso F q).hom p ≫
          ((QB.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
            (F.rightDerived p).map ((B.homologyOp q).unop.symm).hom =
      homologyMap (QA.secondFamilyNatRowInjectiveIso F q).hom p ≫
        ((QA.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
          (F.rightDerived p).map ((A.homologyOp q).unop.symm).hom ≫
            (F.rightDerived p).map (homologyMap f q) := by
  have hr := congrArg (fun t => homologyMap t p)
    (secondFamilyNatRowInjectiveIso_complexMap QA QB f w hw F q)
  simp only [homologyMap_comp] at hr
  rw [← Category.assoc, ← Category.assoc, hr, Category.assoc, Category.assoc,
    secondFamilyInjectiveComplexMap_computes_assoc QA QB f w hw F p q,
    ← Functor.map_comp, homologyLabel_naturality f q, Functor.map_comp]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
