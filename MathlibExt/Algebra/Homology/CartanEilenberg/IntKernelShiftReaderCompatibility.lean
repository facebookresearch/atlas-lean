/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalShiftTranslatedReaderEquality
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelPhysicalRowComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelStoredUnit

/-!
# The shifted original column reader of the given-CE kernel model

The actual nonnegative first-page cochain reader factors through the same
original native shifted-column reader, row homology-unop label and stored
homology resolution. This is the pointwise form of the constructed physical
row comparison, not an additional first-page equality hypothesis.

The existing native second-page/stored-resolution reader and its actual
augmentation unit are retained unchanged. No ordinary derived comparison
or new product-preservation premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive]
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

local notation "M" => F.op.mapBicomplexInt Q.bicomplex
local notation "hneg" => Q.secondFamilyKernelNegativeSupport F

/-- The given-Q native first-page reader uses the same original shifted-column components. -/
theorem secondFamilyKernelPageOneRowNatIso_hom_f_shiftReader (p : ℕ) (q : ℤ) :
    (Q.secondFamilyKernelPageOneRowNatIso F q).hom.f p =
      (productTotalKernelFirstPagePrimitiveColumnIso M hneg p q).hom ≫
        (productTotalNativeE1ColumnOriginalRowIso M hneg p q).hom ≫
        (M.dualResolutionRowHomologyTermIso (p : ℤ) q).hom ≫
        (Q.secondFamilyNatRowInjectiveIso F q).hom.f p := by
  rw [Q.secondFamilyKernelPageOneRowNatIso_eq_physical F q]
  change (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f (p : ℤ) ≫
      (Q.secondFamilyNatRowInjectiveIso F q).hom.f p = _
  rw [productTotalKernelFirstPagePhysicalRowIso_hom_f_shiftReader]
  simp only [Category.assoc]

end CochainComplex.InjectiveCartanEilenbergResolutionInt

