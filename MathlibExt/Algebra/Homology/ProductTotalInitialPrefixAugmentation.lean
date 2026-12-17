/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductBandPrefix
public import MathlibExt.Algebra.Homology.ProductTotalAdjacentBandMaps
public import MathlibExt.Algebra.Homology.RowZeroTotalAugmentationToOriginal

/-!
# Original augmentation at the first product-total prefix

The existing band-to-prefix and one-column comparisons identify the
width-one prefix with the original resolution row zero. The comparison
retains its actual total coordinate. Consequently the original native
row-zero total augmentation, after unop and this prefix projection,
reads the original row-zero augmentation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
    [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "L" => productTotalResolutionColumn M 0
local notation "pr" N => countableProductPrefixProjection K X χ b a hr N

/-- The actual width-one prefix is its original resolution row zero. -/
def productTotalPrefixOneOriginalColumnIso :
    letI : ∀ n : ℤ, HasProduct (productTotalNatFamily M n) :=
      fun n => productTotalNatHasProduct M hneg n
    countableProductPrefix K X χ b a hr 1 ≅ L :=
  letI : ∀ n : ℤ, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  (countableProductZeroBandPrefixIso K X χ b a hr 1).symm ≪≫
    productTotalOneBandColumnIso M hneg 0 ≪≫
    HomologicalComplex.Hom.isoOfComponents (fun n : ℤ => L.XIsoOfEq (sub_zero n))
      (by
        intro i j hij
        simp [CochainComplex.twoColumnTranslationEmbedding, HomologicalComplex.XIsoOfEq,
          ComplexShape.Embedding.restrictionFunctor, HomologicalComplex.restriction])

/-- The comparison reads the original total injection at resolution coordinate zero. -/
theorem productTotalPrefixOneOriginalColumnIso_projection_f (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (pr 1 ≫ (productTotalPrefixOneOriginalColumnIso M hneg).hom).f n =
      productTotalProjection M n 0 n (add_zero n) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  change ((χ n).hom ≫ Pi.finitePrefixProjection 1 (X n)) ≫
      (Pi.lift (fun r : Pi.finiteBandIndex 0 1 =>
          Pi.π (fun k : Fin 1 => X n k.val) r.1) ≫
        (Pi.π (fun r : Pi.finiteBandIndex 0 1 => X n r.1.val)
          (Pi.finiteBandOneIndex 0) ≫ (L.XIsoOfEq (sub_zero n)).hom)) =
    productTotalProjection M n 0 n (add_zero n)
  calc
    _ = (χ n).hom ≫ Pi.π (X n) 0 ≫ (L.XIsoOfEq (sub_zero n)).hom := by
      simp [Pi.finitePrefixProjection, Category.assoc]
    _ = productTotalNatProjection M n 0 ≫ (L.XIsoOfEq (sub_zero n)).hom := by
      rw [← Category.assoc, productTotalNatTermIso_hom_π]
    _ = _ := by
      simp [productTotalNatProjection, productTotalProjection, productTotalResolutionColumn,
        HomologicalComplex.XIsoOfEq]

variable (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A)
    (w : M.flip.d 1 0 ≫ α = 0)

/-- The original total coaugmentation reads the actual augmentation in the width-one prefix. -/
theorem productTotalPrefixOneOriginalColumnIso_rowZeroAugmentation :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (unopFunctor C (.down ℤ)).map
        (rowZeroTotalAugmentationToOriginal M A α w).op ≫
      pr 1 ≫ (productTotalPrefixOneOriginalColumnIso M hneg).hom =
        (unopFunctor C (.down ℤ)).map α.op := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  ext n
  change ((rowZeroTotalAugmentationToOriginal M A α w).f n).unop ≫
      (pr 1 ≫ (productTotalPrefixOneOriginalColumnIso M hneg).hom).f n = (α.f n).unop
  rw [productTotalPrefixOneOriginalColumnIso_projection_f]
  change ((rowZeroTotalAugmentationToOriginal M A α w).f n).unop ≫
    (M.ιTotal (.down ℤ) n 0 n (add_zero n)).unop = (α.f n).unop
  rw [← unop_comp, ι_rowZeroTotalAugmentationToOriginal]

end HomologicalComplex₂
