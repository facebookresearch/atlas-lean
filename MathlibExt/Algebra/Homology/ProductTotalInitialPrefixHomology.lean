/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalInitialPrefixAugmentation
public import MathlibExt.Algebra.Homology.ProductTotalOneBandHomologyReader

/-!
# The original first-prefix augmentation in the one-band homology reader

The native phase/shift reader at resolution degree zero agrees with the
original width-one prefix comparison. The actual total coaugmentation
therefore reads the original row-zero homology map in this same chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "pr" N => countableProductPrefixProjection K X χ b a hr N
local notation "ε" => countableProductZeroBandPrefixIso K X χ b a hr 1

/-- The actual phase/shift homology reader agrees with the original first-prefix chart. -/
theorem productTotalPrefixOneOriginalColumnIso_homology_reader (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    homologyMap ε.inv n ≫
        (productTotalOneBandOriginalHomologyIso M hneg 0 n n (sub_zero n)).hom =
      homologyMap (productTotalPrefixOneOriginalColumnIso M hneg).hom n := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [productTotalOneBandOriginalHomologyIso_zero_hom, ← homologyMap_comp]
  apply congrArg (fun f => homologyMap f n)
  ext i
  change ε.inv.f i ≫ ((productTotalNativeBandColumnShiftIso M hneg 0).hom ≫
      (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app
        (productTotalResolutionColumn M 0)).f i =
    ε.inv.f i ≫ ((productTotalOneBandTermIso M hneg 0 i).hom ≫
      ((productTotalResolutionColumn M 0).XIsoOfEq (sub_zero i)).hom)
  rw [productTotalOneBandOriginalHomologyIso_zero_component]

variable (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A)
    (w : M.flip.d 1 0 ≫ α = 0)

/-- The actual coaugmentation has the original row-zero homology in the same native chart. -/
theorem productTotalPrefixOne_coaugmentation_homology_reader (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    homologyMap ((unopFunctor C (.down ℤ)).map
        (rowZeroTotalAugmentationToOriginal M A α w).op ≫ pr 1) n ≫
      homologyMap ε.inv n ≫
        (productTotalOneBandOriginalHomologyIso M hneg 0 n n (sub_zero n)).hom =
      homologyMap ((unopFunctor C (.down ℤ)).map α.op) n := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [productTotalPrefixOneOriginalColumnIso_homology_reader,
    ← homologyMap_comp, Category.assoc,
    productTotalPrefixOneOriginalColumnIso_rowZeroAugmentation]

end HomologicalComplex₂
