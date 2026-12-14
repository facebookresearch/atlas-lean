/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyCoefficientRows

/-!
# Ordinary CE second-page coefficient naturality

The actual coefficient spectral-sequence map commutes with the original
phase-normalized second-page comparison to `RᵖF(HᑫA)`. The homology-resolution
map is the map of the same stored injective resolution, including degree
zero. No invertibility or exactness condition is imposed on the coefficient
transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => F.op.mapBicomplexInt Q.bicomplex
local notation "KG" => G.op.mapBicomplexInt Q.bicomplex

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

/-- The original ordinary second-page chart preserves arbitrary additive coefficient maps. -/
@[reassoc]
theorem secondFamilyPageTwoDerivedIso_naturality (p : ℕ) (q : ℤ) :
    ((ResolutionProductTailCoefficient.spectralSequenceMap Q.bicomplex α).hom 2 (by omega)).f
        ((p : ℤ), q) ≫ (Q.secondFamilyPageTwoDerivedIso G p q).hom =
      (Q.secondFamilyPageTwoDerivedIso F p q).hom ≫
        (NatTrans.rightDerived α p).app (A.homology q) := by
  dsimp only [secondFamilyPageTwoDerivedIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [ResolutionProductTailCoefficient.secondPageHomologyResolution_naturality_assoc
      Q.bicomplex α (p : ℤ) q,
    HomologicalComplex.nonnegativeIntNatHomologyIso_naturality_assoc
      (ResolutionProductTailCoefficient.horizontalHomologyMap Q.bicomplex α q) p,
    secondFamilyNatRowDerivedOriginal_naturality Q α p q]

/-- The all-integer display has the same natural ordinary map in nonnegative degree and zero below. -/
@[reassoc]
theorem secondFamilyPageTwoAllIntIso_naturality (p q : ℤ) :
    ((ResolutionProductTailCoefficient.spectralSequenceMap Q.bicomplex α).hom 2 (by omega)).f (p, q) ≫
        (Q.secondFamilyPageTwoAllIntIso G p q).hom =
      (Q.secondFamilyPageTwoAllIntIso F p q).hom ≫
        (show (match p with
          | Int.ofNat n => (F.rightDerived n).obj (A.homology q)
          | Int.negSucc _ => (0 : D)) ⟶
            (match p with
            | Int.ofNat n => (G.rightDerived n).obj (A.homology q)
            | Int.negSucc _ => (0 : D)) from
          match p with
          | Int.ofNat n => (NatTrans.rightDerived α n).app (A.homology q)
          | Int.negSucc _ => 0) := by
  cases p with
  | ofNat p => exact secondFamilyPageTwoDerivedIso_naturality Q α p q
  | negSucc p => exact (isZero_zero D).eq_of_tgt _ _

end CochainComplex.InjectiveCartanEilenbergResolutionInt
