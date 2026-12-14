/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SingleInjectiveNaturality
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComplexNaturality
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelStoredUnit

/-!
# Native second-page readers and units for single-resolution coefficient maps

The canonical complex lifts retain the native ordinary-derived second-page
reader. Transport through the existing kernel model preserves the same
reader and its original degree-zero unit. Source injectivity gives higher
ordinary-derived vanishing and therefore the positive-column second-page
vanishing of these actual models.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [∀ X : C, Injective X]
  {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

local notation "S" => ofSelfSpectralSequenceFunctor F
local notation "K" => ofSelfKernelSpectralSequenceFunctor F

/-- Canonical complex maps retain the native second-page ordinary-derived coefficient map. -/
@[reassoc]
theorem ofSelfPageTwoReader_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (((S.map f).hom 2 (by omega)).f ((p : ℤ), q)) ≫
        ((ofSelf B).secondFamilyPageTwoDerivedIso F p q).hom =
      ((ofSelf A).secondFamilyPageTwoDerivedIso F p q).hom ≫
        (F.rightDerived p).map (homologyMap f q) :=
  secondFamilyPageTwoDerivedIso_complexMap (ofSelf A) (ofSelf B) f
    (ofSelfBicomplexMap f) (ofSelfBicomplexMap_comp_aug f) F p q

/-- The actual kernel second-page reader retains the same derived coefficient map. -/
@[reassoc]
theorem ofSelfKernelPageTwoReader_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (((K.map f).hom 2 (by omega)).f ((p : ℤ), q)) ≫
        ((ofSelf B).secondFamilyKernelPageTwoDerivedIso F p q).hom =
      ((ofSelf A).secondFamilyKernelPageTwoDerivedIso F p q).hom ≫
        (F.rightDerived p).map (homologyMap f q) := by
  let eA := (ofSelf A).secondFamilyKernelSpectralSequenceIso F
  let eB := (ofSelf B).secondFamilyKernelSpectralSequenceIso F
  let i := ((p : ℤ), q)
  have hi : ((eA.inv.hom 2 (by omega)).f i) ≫
      ((eA.hom.hom 2 (by omega)).f i) = 𝟙 _ := by
    have h := congrArg
      (fun t : (ofSelf A).secondFamilyKernelSpectralSequence F ⟶
          (ofSelf A).secondFamilyKernelSpectralSequence F => (t.hom 2 (by omega)).f i)
      eA.inv_hom_id
    exact h
  have hA := (ofSelf A).secondFamilyKernelPageTwoDerivedIso_comparison F p q
  have hB := (ofSelf B).secondFamilyKernelPageTwoDerivedIso_comparison F p q
  have hAi : ((eA.inv.hom 2 (by omega)).f i) ≫
      ((ofSelf A).secondFamilyPageTwoDerivedIso F p q).hom =
        ((ofSelf A).secondFamilyKernelPageTwoDerivedIso F p q).hom := by
    rw [← hA, ← Category.assoc, hi, Category.id_comp]
  change (((eA.inv.hom 2 (by omega)).f i) ≫
      (((S.map f).hom 2 (by omega)).f i) ≫ ((eB.hom.hom 2 (by omega)).f i)) ≫
        ((ofSelf B).secondFamilyKernelPageTwoDerivedIso F p q).hom = _
  calc
    _ = ((eA.inv.hom 2 (by omega)).f i) ≫ (((S.map f).hom 2 (by omega)).f i) ≫
        (((eB.hom.hom 2 (by omega)).f i) ≫
          ((ofSelf B).secondFamilyKernelPageTwoDerivedIso F p q).hom) := by
      simp only [Category.assoc]
    _ = ((eA.inv.hom 2 (by omega)).f i) ≫ (((S.map f).hom 2 (by omega)).f i) ≫
        ((ofSelf B).secondFamilyPageTwoDerivedIso F p q).hom := by rw [hB]
    _ = ((eA.inv.hom 2 (by omega)).f i) ≫
        ((ofSelf A).secondFamilyPageTwoDerivedIso F p q).hom ≫
          (F.rightDerived p).map (homologyMap f q) := by
      rw [ofSelfPageTwoReader_naturality]
    _ = _ := by rw [← Category.assoc, hAi]

/-- The original native degree-zero units commute with the actual kernel coefficient maps. -/
@[reassoc]
theorem ofSelfKernelPageTwoUnit_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (q : ℤ) :
    (ofSelf A).secondFamilyKernelPageTwoNativeUnit F q ≫
        (((K.map f).hom 2 (by omega)).f (0, q)) =
      F.map (homologyMap f q) ≫ (ofSelf B).secondFamilyKernelPageTwoNativeUnit F q := by
  apply (cancel_mono ((ofSelf B).secondFamilyKernelPageTwoDerivedIso F 0 q).hom).1
  calc
    _ = (ofSelf A).secondFamilyKernelPageTwoNativeUnit F q ≫
        ((((K.map f).hom 2 (by omega)).f (0, q)) ≫
          ((ofSelf B).secondFamilyKernelPageTwoDerivedIso F 0 q).hom) :=
      Category.assoc _ _ _
    _ = (ofSelf A).secondFamilyKernelPageTwoNativeUnit F q ≫
        ((ofSelf A).secondFamilyKernelPageTwoDerivedIso F 0 q).hom ≫
          (F.rightDerived 0).map (homologyMap f q) := by
      rw [ofSelfKernelPageTwoReader_naturality]
    _ = F.toRightDerivedZero.app (A.homology q) ≫
        (F.rightDerived 0).map (homologyMap f q) := by
      rw [← Category.assoc, secondFamilyKernelPageTwoNativeUnit_comp]
    _ = F.map (homologyMap f q) ≫ F.toRightDerivedZero.app (B.homology q) :=
      (F.toRightDerivedZero.naturality (homologyMap f q)).symm
    _ = _ := by rw [Category.assoc, secondFamilyKernelPageTwoNativeUnit_comp]

/-- Injectivity of the source homology object makes its original native unit invertible. -/
instance ofSelfKernelPageTwoNativeUnit_isIso (A : CochainComplex C ℤ) (q : ℤ) :
    IsIso ((ofSelf A).secondFamilyKernelPageTwoNativeUnit F q) := by
  have h : (ofSelf A).secondFamilyKernelPageTwoNativeUnit F q =
      F.toRightDerivedZero.app (A.homology q) ≫
        ((ofSelf A).secondFamilyKernelPageTwoDerivedIso F 0 q).inv := by
    rw [← secondFamilyKernelPageTwoNativeUnit_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- Source injectivity earns positive-column vanishing in the actual native second page. -/
theorem ofSelfKernelPageTwo_succ_isZero (A : CochainComplex C ℤ) (p : ℕ) (q : ℤ) :
    IsZero (((K.obj A).page 2).X (((p + 1 : ℕ) : ℤ), q)) :=
  IsZero.of_iso (F.isZero_rightDerived_obj_injective_succ p (A.homology q))
    ((ofSelf A).secondFamilyKernelPageTwoDerivedIso F (p + 1) q)

end CochainComplex.InjectiveCartanEilenbergResolutionInt
