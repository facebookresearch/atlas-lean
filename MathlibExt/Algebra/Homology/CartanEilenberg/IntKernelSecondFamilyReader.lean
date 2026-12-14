/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelTotal
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComparison

/-!
# The original given CE reader in the native kernel-prefix sequence

The given CE resolution and its cellwise coefficient image retain their
original product total. Its earned tail-model comparison transports the
actual native sequence to the kernel-prefix sequence. The ordinary second
page reader is then the existing comparison through the same stored
injective resolution and original cohomology object.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive]
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

local notation "M" => F.op.mapBicomplexInt Q.bicomplex

/-- The original CE negative-resolution field is retained after the actual cellwise image. -/
theorem secondFamilyKernelNegativeSupport (i r : ℤ) (hr : r < 0) :
    IsZero ((M.X i).X r) :=
  F.op.map_isZero (Q.vanishes i r hr)

/-- The actual native kernel-prefix sequence of the same original mapped CE total. -/
def secondFamilyKernelSpectralSequence :
    SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 :=
  productTotalKernelSpectralSequence M (Q.secondFamilyKernelNegativeSupport F)

/-- The earned original tail-model map gives the native whole-sequence comparison. -/
def secondFamilyKernelSpectralSequenceIso :
    M.dualResolutionTailSpectralSequence ≅ Q.secondFamilyKernelSpectralSequence F :=
  productTotalSpectralSequenceModelIso M (Q.secondFamilyKernelNegativeSupport F)

/-- The actual whole-page model map restricts to the entire nonnegative
first-page row, with its original differential. -/
def secondFamilyKernelPageOneRowNatModelIso (q : ℤ) :
    (M.dualResolutionTailSpectralSequence.firstPageRow q).restriction
        ComplexShape.embeddingUpNat ≅
      ((Q.secondFamilyKernelSpectralSequence F).firstPageRow q).restriction
        ComplexShape.embeddingUpNat :=
  (ComplexShape.embeddingUpNat.restrictionFunctor D).mapIso
    (((ComplexShape.embeddingUpIntRow q).restrictionFunctor D).mapIso
      ((CategoryTheory.SpectralSequence.pageFunctor D
        (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 1 le_rfl).mapIso
          (Q.secondFamilyKernelSpectralSequenceIso F)))

/-- Restricting the computed whole-page comparison gives the same stored
injective-resolution complex, with its actual differential. -/
def secondFamilyKernelPageOneRowNatIso (q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequence F).firstPageRow q).restriction
        ComplexShape.embeddingUpNat ≅
      (F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex :=
  (Q.secondFamilyKernelPageOneRowNatModelIso F q).symm ≪≫
    Q.secondFamilyPageOneRowNatIso F q

/-- The stored row reader retains the actual original native first-page model map. -/
@[reassoc]
theorem secondFamilyKernelPageOneRowNatIso_comparison (q : ℤ) :
    (Q.secondFamilyKernelPageOneRowNatModelIso F q).hom ≫
        (Q.secondFamilyKernelPageOneRowNatIso F q).hom =
      (Q.secondFamilyPageOneRowNatIso F q).hom := by
  rw [secondFamilyKernelPageOneRowNatIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The full interval keeps the original given-Q right hyper-derived model object. -/
def secondFamilyKernelFullHyperDerivedIso (n : ℤ) :
    ((productTotalKernelSpectralObject M (Q.secondFamilyKernelNegativeSupport F)).H n).obj
      (CategoryTheory.ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
        F.rightHyperDerivedOfInt A Q n :=
  productTotalKernelFullHomologyIso M (Q.secondFamilyKernelNegativeSupport F) n ≪≫
    F.rightMappedTotalHomologyIsoInt A Q n

/-- The actual full-interval model map retains the original given-Q
reader of the same opposite-category total homology. -/
@[reassoc]
theorem secondFamilyKernelFullHyperDerivedIso_comparison (n : ℤ) :
    ((productTotalSpectralObjectModelIso M
      (Q.secondFamilyKernelNegativeSupport F)).hom.hom n).app
        (CategoryTheory.ComposableArrows.mk₁
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (Q.secondFamilyKernelFullHyperDerivedIso F n).hom =
      (M.dualResolutionTailSpectralObjectFullIso n).hom ≫
        (F.rightMappedTotalHomologyIsoInt A Q n).hom := by
  rw [secondFamilyKernelFullHyperDerivedIso, Iso.trans_hom, ← Category.assoc,
    productTotalSpectralObjectModelIso_full]

variable [HasInjectiveResolutions C]

/-- The actual kernel-prefix second page uses the existing ordinary reader
through the same given CE homology resolution, for all p and integer q. -/
def secondFamilyKernelPageTwoDerivedIso (p : ℕ) (q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequence F).page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj (A.homology q) := by
  let e := (CategoryTheory.SpectralSequence.pageFunctor D
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega)).mapIso
      (Q.secondFamilyKernelSpectralSequenceIso F).symm
  exact (HomologicalComplex.eval D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))
    ((p : ℤ), q)).mapIso e ≪≫ Q.secondFamilyPageTwoDerivedIso F p q

/-- The new model reader retains the original native ordinary second-page comparison. -/
@[reassoc]
theorem secondFamilyKernelPageTwoDerivedIso_comparison (p : ℕ) (q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequenceIso F).hom.hom 2 (by omega)).f ((p : ℤ), q) ≫
        (Q.secondFamilyKernelPageTwoDerivedIso F p q).hom =
      (Q.secondFamilyPageTwoDerivedIso F p q).hom := by
  let e := Q.secondFamilyKernelSpectralSequenceIso F
  have hc : (e.hom.hom 2 (by omega)).f ((p : ℤ), q) ≫
      (e.inv.hom 2 (by omega)).f ((p : ℤ), q) = 𝟙 _ := by
    have h := congrArg (fun f => (f.hom 2 (by omega)).f ((p : ℤ), q)) e.hom_inv_id
    simpa only [CategoryTheory.SpectralSequence.comp_hom, HomologicalComplex.comp_f,
      CategoryTheory.SpectralSequence.id_hom, HomologicalComplex.id_f] using h
  change (e.hom.hom 2 (by omega)).f ((p : ℤ), q) ≫
      ((e.inv.hom 2 (by omega)).f ((p : ℤ), q) ≫
        (Q.secondFamilyPageTwoDerivedIso F p q).hom) = _
  rw [← Category.assoc, hc, Category.id_comp]

/-- Every original stored degree-zero unit map is preserved under the
actual model transport and the unchanged native ordinary reader. -/
theorem secondFamilyKernelPageTwoDerivedIso_unit {U : D} (q : ℤ)
    (u : U ⟶ (M.dualResolutionTailSpectralSequence.page 2).X (0, q)) :
    u ≫ ((Q.secondFamilyKernelSpectralSequenceIso F).hom.hom 2 (by omega)).f (0, q) ≫
        (Q.secondFamilyKernelPageTwoDerivedIso F 0 q).hom =
      u ≫ (Q.secondFamilyPageTwoDerivedIso F 0 q).hom := by
  rw [secondFamilyKernelPageTwoDerivedIso_comparison Q F 0 q]

/-- The all-integer second page retains the original ordinary reader
in nonnegative resolution degree and its actual zero object below zero. -/
def secondFamilyKernelPageTwoAllIntIso (p q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequence F).page 2).X (p, q) ≅
      (match p with
      | Int.ofNat n => (F.rightDerived n).obj (A.homology q)
      | Int.negSucc _ => (0 : D)) := by
  let e := (CategoryTheory.SpectralSequence.pageFunctor D
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega)).mapIso
      (Q.secondFamilyKernelSpectralSequenceIso F).symm
  exact (HomologicalComplex.eval D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))
    (p, q)).mapIso e ≪≫ Q.secondFamilyPageTwoAllIntIso F p q

variable [PreservesFiniteLimits F]

/-- In degree zero the actual kernel-prefix page has the same canonical
ordinary unit reader to the original coefficient image. -/
def secondFamilyKernelPageTwoZeroCoefficientIso (q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequence F).page 2).X (0, q) ≅ F.obj (A.homology q) :=
  Q.secondFamilyKernelPageTwoDerivedIso F 0 q ≪≫
    F.rightDerivedZeroIsoSelf.app (A.homology q)

end CochainComplex.InjectiveCartanEilenbergResolutionInt
