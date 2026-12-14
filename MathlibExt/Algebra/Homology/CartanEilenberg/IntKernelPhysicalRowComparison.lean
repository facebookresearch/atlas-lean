/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelSecondFamilyReader
public import MathlibExt.Algebra.Homology.ProductTotalFirstPagePhysicalRow

/-!
# The given CE row reader through the actual physical first-page row

The native whole-page map restricts to the same nonnegative row whether
it is restricted directly or through the generic physical-row model.
The given CE reader is the restriction of the actual physical-row
comparison followed by the same stored injective-resolution comparison.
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
local notation "hneg" => Q.secondFamilyKernelNegativeSupport F

/-- The given-Q nonnegative row model is the restriction of the same
actual generic first-page cochain model. -/
theorem secondFamilyKernelPageOneRowNatModelIso_eq_physicalModel (q : ℤ) :
    Q.secondFamilyKernelPageOneRowNatModelIso F q =
      (ComplexShape.embeddingUpNat.restrictionFunctor D).mapIso
        (productTotalFirstPageRowModelIso M hneg q) := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro p
  rfl

/-- The same given-Q reader factors through the actual entire physical
row and its same stored native injective-resolution complex. -/
theorem secondFamilyKernelPageOneRowNatIso_eq_physical (q : ℤ) :
    Q.secondFamilyKernelPageOneRowNatIso F q =
      (ComplexShape.embeddingUpNat.restrictionFunctor D).mapIso
          (productTotalKernelFirstPagePhysicalRowIso M hneg q) ≪≫
        Q.secondFamilyNatRowInjectiveIso F q := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro p
  let a := ((Q.secondFamilyKernelSpectralSequenceIso F).inv.hom 1 le_rfl).f ((p : ℤ), q)
  let b := (M.dualResolutionTailFirstPageRowUntwistedIso q).hom.f (p : ℤ)
  let c := (Q.secondFamilyNatRowInjectiveIso F q).hom.f p
  change a ≫ (b ≫ c) = (a ≫ b) ≫ c
  exact (Category.assoc a b c).symm

/-- Every retained resolution-degree component is the original full-page
inverse map followed by the actual physical and stored-resolution readers. -/
theorem secondFamilyKernelPageOneRowNatIso_hom_f (p : ℕ) (q : ℤ) :
    (Q.secondFamilyKernelPageOneRowNatIso F q).hom.f p =
      ((Q.secondFamilyKernelSpectralSequenceIso F).inv.hom 1 le_rfl).f ((p : ℤ), q) ≫
        (M.dualResolutionTailFirstPageRowUntwistedIso q).hom.f (p : ℤ) ≫
          (Q.secondFamilyNatRowInjectiveIso F q).hom.f p := rfl

end CochainComplex.InjectiveCartanEilenbergResolutionInt
