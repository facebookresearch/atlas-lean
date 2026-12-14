/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.PostcompositionResolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedCoefficientNaturality
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntInfinityGradedObstruction
public import MathlibExt.Algebra.Homology.FiniteColumnProductTotalDegreeComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension

/-!
# Exact target comparison through the stored CE cohomology resolution

The native phase-normalized second page computes cohomology on the stored
source injective resolution. Applying a homology-preserving target functor
to this calculation gives an E₂ comparison. The supplied-resolution formula
identifies it with the canonical ordinary right-derived postcomposition map,
including the original homology-op transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD uE vE

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive] [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

/-- The actual signed and nonnegative row comparisons compute the stored resolution before derivation. -/
def secondFamilyPageTwoStoredResolutionIso (p : ℕ) (q : ℤ) :
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).X ((p : ℤ), q) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj (Q.homologyInjectiveResolution q).cocomplex).homology p :=
  (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailE2HomologyResolutionIso (p : ℤ) q ≪≫
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionHorizontalHomologyComplex q).
      nonnegativeIntNatHomologyIso p ≪≫
        (HomologicalComplex.homologyFunctor D (.up ℕ) p).mapIso
          (Q.secondFamilyNatRowInjectiveIso F q)

variable [HasInjectiveResolutions C]

/-- The ordinary chart retains the stored resolution comparison and original homology-op endpoint. -/
theorem secondFamilyPageTwoDerivedIso_hom_stored (p : ℕ) (q : ℤ) :
    (Q.secondFamilyPageTwoDerivedIso F p q).hom =
      (Q.secondFamilyPageTwoStoredResolutionIso F p q).hom ≫
        ((Q.homologyInjectiveResolution q).isoRightDerivedObj F p).inv ≫
          (F.rightDerived p).map ((A.homologyOp q).unop.symm.hom) := by
  simp only [secondFamilyPageTwoDerivedIso, secondFamilyPageTwoStoredResolutionIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]

/-- The degree-zero input uses the original stored-resolution cycle and its homology projection. -/
def secondFamilyStoredNativeUnit (q : ℤ) : F.obj (A.homology q) ⟶
    ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).X (0, q) :=
  F.map (A.homologyOp q).unop.symm.inv ≫
    (Q.homologyInjectiveResolution q).toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀ ((F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex)).hom ≫
          (Q.secondFamilyPageTwoStoredResolutionIso F 0 q).inv

/-- The native stored-resolution input gives the original ordinary degree-zero unit. -/
@[reassoc]
theorem secondFamilyStoredNativeUnit_comparison (q : ℤ) :
    Q.secondFamilyStoredNativeUnit F q ≫ (Q.secondFamilyPageTwoDerivedIso F 0 q).hom =
      F.toRightDerivedZero.app (A.homology q) := by
  let I := Q.homologyInjectiveResolution q
  let a := (A.homologyOp q).unop.symm
  calc
    _ = F.map a.inv ≫ F.toRightDerivedZero.app (Opposite.unop (A.op.homology q)) ≫
        (F.rightDerived 0).map a.hom := by
      simp only [secondFamilyStoredNativeUnit, secondFamilyPageTwoDerivedIso_hom_stored,
        I.toRightDerivedZero_eq F, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [← Category.assoc, F.toRightDerivedZero.naturality a.inv, Category.assoc,
        ← Functor.map_comp, a.inv_hom_id, Functor.map_id, Category.comp_id]

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] [H.PreservesHomology]
  (b : ℤ) (hupper : ∀ i r : ℤ, b ≤ r →
    IsZero (((F.op.mapBicomplexInt Q.bicomplex).X i).X r))

local instance : ((F ⋙ H).op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) := by
  change (H.op.mapBicomplexInt (F.op.mapBicomplexInt Q.bicomplex)).HasTotal (.down ℤ)
  exact hasTotal_map_of_finiteColumns (F.op.mapBicomplexInt Q.bicomplex) H
    (Q.secondFamilyMappedNegativeSupport F) b hupper

/-- Target comparison induced by the actual phase-normalized stored-resolution cohomology. -/
def secondFamilyPageTwoStoredTargetIso (p : ℕ) (q : ℤ) :
    H.obj (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).
        X ((p : ℤ), q)) ≅
      (((F ⋙ H).op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).
        X ((p : ℤ), q) :=
  H.mapIso (Q.secondFamilyPageTwoStoredResolutionIso F p q) ≪≫
    ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) p H).app
      ((F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex)).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℕ) p).mapIso
      ((Functor.mapHomologicalComplexCompIso (F := F) (G := H)
        (Iso.refl (F ⋙ H)) (.up ℕ)).app (Q.homologyInjectiveResolution q).cocomplex) ≪≫
      (Q.secondFamilyPageTwoStoredResolutionIso (F ⋙ H) p q).symm

/-- The canonical ordinary target comparison uses the same native second-page charts. -/
def secondFamilyPageTwoDerivedTargetIso (p : ℕ) (q : ℤ) :
    H.obj (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).
        X ((p : ℤ), q)) ≅
      (((F ⋙ H).op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).
        X ((p : ℤ), q) :=
  H.mapIso (Q.secondFamilyPageTwoDerivedIso F p q) ≪≫
    ((F.rightDerivedCompIso H p).app (A.homology q)).symm ≪≫
      (Q.secondFamilyPageTwoDerivedIso (F ⋙ H) p q).symm

/-- The stored-resolution cochain calculation is the canonical ordinary E₂ target comparison. -/
theorem secondFamilyPageTwoStoredTargetIso_eq_derived (p : ℕ) (q : ℤ) :
    Q.secondFamilyPageTwoStoredTargetIso F H b hupper p q =
      Q.secondFamilyPageTwoDerivedTargetIso F H b hupper p q := by
  let I := Q.homologyInjectiveResolution q
  let a := (A.homologyOp q).unop.symm
  let χ := (Functor.mapHomologicalComplexCompIso (F := F) (G := H)
    (Iso.refl (F ⋙ H)) (.up ℕ)).app I.cocomplex
  have hχ : χ.hom = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  have hI := Functor.rightDerivedCompIso_inv_app_resolution F H I p
  have ha : H.map ((F.rightDerived p).map a.hom) ≫
        (F.rightDerivedCompIso H p).inv.app (A.homology q) =
      (F.rightDerivedCompIso H p).inv.app (Opposite.unop (A.op.homology q)) ≫
        ((F ⋙ H).rightDerived p).map a.hom := by
    simpa only [Functor.comp_map] using (F.rightDerivedCompIso H p).inv.naturality a.hom
  apply Iso.ext
  apply (cancel_mono (Q.secondFamilyPageTwoDerivedIso (F ⋙ H) p q).hom).1
  simp only [secondFamilyPageTwoStoredTargetIso, secondFamilyPageTwoDerivedTargetIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [secondFamilyPageTwoDerivedIso_hom_stored Q (F ⋙ H) p q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hχ, Functor.map_id, Category.id_comp]
  rw [secondFamilyPageTwoDerivedIso_hom_stored Q F p q]
  simp only [Functor.map_comp, Category.assoc]
  rw [ha, hI]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Functor.map_id, Category.comp_id, Category.id_comp]

/-- The actual stored-resolution target map preserves the original ordinary second-page computation. -/
@[reassoc]
theorem secondFamilyPageTwoStoredTargetIso_comparison (p : ℕ) (q : ℤ) :
    (Q.secondFamilyPageTwoStoredTargetIso F H b hupper p q).hom ≫
        (Q.secondFamilyPageTwoDerivedIso (F ⋙ H) p q).hom =
      H.map (Q.secondFamilyPageTwoDerivedIso F p q).hom ≫
        (F.rightDerivedCompIso H p).inv.app (A.homology q) := by
  rw [secondFamilyPageTwoStoredTargetIso_eq_derived]
  simp only [secondFamilyPageTwoDerivedTargetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section TargetNaturality

variable (V : D ⥤ E) [V.Additive] [V.PreservesHomology]

local instance : ((F ⋙ V).op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) := by
  change (V.op.mapBicomplexInt (F.op.mapBicomplexInt Q.bicomplex)).HasTotal (.down ℤ)
  exact hasTotal_map_of_finiteColumns (F.op.mapBicomplexInt Q.bicomplex) V
    (Q.secondFamilyMappedNegativeSupport F) b hupper

/-- Target transformations preserve the comparison through the actual CE coefficient page map. -/
@[reassoc]
theorem secondFamilyPageTwoStoredTargetIso_naturality_target (τ : H ⟶ V) (p : ℕ) (q : ℤ) :
    τ.app (((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence.page 2).
        X ((p : ℤ), q)) ≫ (Q.secondFamilyPageTwoStoredTargetIso F V b hupper p q).hom =
      (Q.secondFamilyPageTwoStoredTargetIso F H b hupper p q).hom ≫
        ((HomologicalComplex₂.ResolutionProductTailCoefficient.spectralSequenceMap Q.bicomplex
          (Functor.whiskerLeft F τ)).hom 2 (by omega)).f ((p : ℤ), q) := by
  apply (cancel_mono (Q.secondFamilyPageTwoDerivedIso (F ⋙ V) p q).hom).1
  simp only [Category.assoc, secondFamilyPageTwoStoredTargetIso_comparison,
    secondFamilyPageTwoStoredTargetIso_comparison_assoc,
    secondFamilyPageTwoDerivedIso_naturality Q (Functor.whiskerLeft F τ) p q]
  rw [← Category.assoc, ← τ.naturality (Q.secondFamilyPageTwoDerivedIso F p q).hom,
    Category.assoc,
    Functor.rightDerivedCompIso_inv_naturality_target_app F H V τ p (A.homology q)]

end TargetNaturality

variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target postcomposition preserves the original native CE degree-zero input. -/
theorem secondFamilyStoredNativeUnit_target (q : ℤ) :
    H.map (Q.secondFamilyStoredNativeUnit F q) ≫
        (Q.secondFamilyPageTwoStoredTargetIso F H b hupper 0 q).hom =
      Q.secondFamilyStoredNativeUnit (F ⋙ H) q := by
  let e := (F.rightDerivedCompIso H 0).app (A.homology q)
  have hzero : H.map (F.toRightDerivedZero.app (A.homology q)) ≫ e.inv =
      (F ⋙ H).toRightDerivedZero.app (A.homology q) := by
    have h : (F ⋙ H).toRightDerivedZero.app (A.homology q) ≫ e.hom =
        H.map (F.toRightDerivedZero.app (A.homology q)) :=
      Functor.toRightDerivedZero_comp_rightDerivedCompIso_hom_app F H (A.homology q)
    rw [← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (Q.secondFamilyPageTwoDerivedIso (F ⋙ H) 0 q).hom).1
  simp only [Category.assoc, secondFamilyPageTwoStoredTargetIso_comparison,
    secondFamilyStoredNativeUnit_comparison]
  rw [← Category.assoc, ← Functor.map_comp, secondFamilyStoredNativeUnit_comparison]
  exact hzero

end CochainComplex.InjectiveCartanEilenbergResolutionInt
