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

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyComplexRows
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexPhase

/-!
# Standard ordinary CE page-two maps for genuine complex lifts

The native page-two map is computed through its actual signed row and the
stored homology injective-resolution map. The original CE augmentation ties
give the native computing square, and homology-unop naturality retains the
original `Hᑫ f` label. Thus the existing ordinary comparison intertwines the
constructed sequence map with `RᵖF(Hᑫ f)` in every natural degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A B : CochainComplex C ℤ} (QA : InjectiveCartanEilenbergResolutionInt A)
  (QB : InjectiveCartanEilenbergResolutionInt B) (f : A ⟶ B)
  (w : QB.bicomplex ⟶ QA.bicomplex)
  (hw : colZeroMap w ≫ QA.aug = QB.aug ≫
    (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
  (F : C ⥤ D) [F.Additive]
  [(F.op.mapBicomplexInt QA.bicomplex).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt QB.bicomplex).HasTotal (.down ℤ)]

/-- The ACTUAL native second-page complex-lift map is the standard ordinary derived map. -/
@[reassoc]
theorem secondFamilyPageTwoDerivedIso_complexMap (p : ℕ) (q : ℤ) :
    ((ResolutionProductTailComplexMorphism.spectralSequenceHom
        (F.op.mapBicomplexIntFunctor.map w)).hom 2 (by omega)).f ((p : ℤ), q) ≫
          (QB.secondFamilyPageTwoDerivedIso F p q).hom =
      (QA.secondFamilyPageTwoDerivedIso F p q).hom ≫
        (F.rightDerived p).map (homologyMap f q) := by
  dsimp only [secondFamilyPageTwoDerivedIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [ResolutionProductTailComplexMorphism.secondPageHomologyResolution_complexMap_assoc
      (F.op.mapBicomplexIntFunctor.map w) (p : ℤ) q,
    HomologicalComplex.nonnegativeIntNatHomologyIso_naturality_assoc
      (secondFamilyHorizontalComplexMap QA QB w F q) p,
    secondFamilyNatRowDerived_complexMap QA QB f w hw F p q]

/-- In degree zero the same native map retains the original cohomology map `Hᑫ f`. -/
@[reassoc]
theorem secondFamilyPageTwoDerivedIso_zero_complexMap (q : ℤ) :
    ((ResolutionProductTailComplexMorphism.spectralSequenceHom
        (F.op.mapBicomplexIntFunctor.map w)).hom 2 (by omega)).f (0, q) ≫
          (QB.secondFamilyPageTwoDerivedIso F 0 q).hom =
      (QA.secondFamilyPageTwoDerivedIso F 0 q).hom ≫
        (F.rightDerived 0).map (homologyMap f q) :=
  secondFamilyPageTwoDerivedIso_complexMap QA QB f w hw F 0 q

/-- The complete integer display has the standard derived map above zero
and the unique zero map in every negative resolution column. -/
@[reassoc]
theorem secondFamilyPageTwoAllIntIso_complexMap (p q : ℤ) :
    ((ResolutionProductTailComplexMorphism.spectralSequenceHom
        (F.op.mapBicomplexIntFunctor.map w)).hom 2 (by omega)).f (p, q) ≫
          (QB.secondFamilyPageTwoAllIntIso F p q).hom =
      (QA.secondFamilyPageTwoAllIntIso F p q).hom ≫
        (show (match p with
          | Int.ofNat n => (F.rightDerived n).obj (A.homology q)
          | Int.negSucc _ => (0 : D)) ⟶
            (match p with
            | Int.ofNat n => (F.rightDerived n).obj (B.homology q)
            | Int.negSucc _ => (0 : D)) from
          match p with
          | Int.ofNat n => (F.rightDerived n).map (homologyMap f q)
          | Int.negSucc _ => 0) := by
  cases p with
  | ofNat p => exact secondFamilyPageTwoDerivedIso_complexMap QA QB f w hw F p q
  | negSucc p => exact (isZero_zero D).eq_of_tgt _ _

end CochainComplex.InjectiveCartanEilenbergResolutionInt
