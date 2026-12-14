/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalBandTranslatedRow
public import MathlibExt.Algebra.Homology.ProductTotalTailModel
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientRows

/-!
# Equality of the original adjacent quotient and computed band readers

The actual tail-model isomorphism identifies the old adjacent quotient
with the native prefix-kernel quotient. Its computed finite-band chart,
followed by the original translated-column chart, preserves the same
original total projection as the existing quotientTranslatedIso.

The original quotient projection is degreewise epic. Hence these are the
same cochain isomorphism, with every original map and phase-free translated
coordinate retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local instance productTotalTranslatedComparisonFamily_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

local notation "K" => (M.total (.down ℤ)).unop
local notation "F" => productTotalNativeTailFunctor M hneg
local notation "old" p => M.dualResolutionTailMap (p : ℤ) ((p : ℤ) + 1) (by omega)
local notation "new" p => F.map (productTotalAdjacentTailArrow p)

/-- The constructed original tail-model maps induce the actual adjacent quotient isomorphism. -/
def productTotalOldAdjacentNativeQuotientIso (p : ℕ) :
    cokernel (old p) ≅ cokernel (new p) :=
  cokernel.mapIso _ _
    (productTotalTailModelIso M hneg ((p : ℤ) + 1))
    (productTotalTailModelIso M hneg (p : ℤ)) (by
      simpa only [productTotalAdjacentTailArrow, Nat.cast_add, Nat.cast_one] using
        productTotalTailModelIso_naturality M hneg (p : ℤ) ((p : ℤ) + 1) (by omega))

/-- The adjacent quotient model map preserves its original quotient projection. -/
@[reassoc (attr := simp)]
theorem productTotalOldAdjacentNativeQuotientIso_π_hom (p : ℕ) :
    cokernel.π (old p) ≫ (productTotalOldAdjacentNativeQuotientIso M hneg p).hom =
      (productTotalTailModelIso M hneg (p : ℤ)).hom ≫ cokernel.π (new p) := by
  simp only [productTotalOldAdjacentNativeQuotientIso, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc]

/-- The old actual adjacent quotient has its computed single-band cochain chart. -/
def productTotalOldAdjacentBandIso (p : ℕ) :
    cokernel (old p) ≅ productTotalNativeBand M hneg p (p + 1) :=
  productTotalOldAdjacentNativeQuotientIso M hneg p ≪≫
    productTotalTailIntervalQuotientIso M hneg (mk₁ (productTotalAdjacentTailArrow p))

/-- The single-band quotient projection retains the same actual tail-model inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalOldAdjacentBandIso_π_hom (p : ℕ) :
    cokernel.π (old p) ≫ (productTotalOldAdjacentBandIso M hneg p).hom =
      (productTotalTailModelIso M hneg (p : ℤ)).hom ≫
        HomologicalComplex.countableProductBandProjection K
          (productTotalNatFamily M) (productTotalNatTermIso M hneg)
          (productTotalNatDiagonal M) (productTotalNatEarlier M)
          (productTotalNatDifferential_rows M hneg) p (p + 1) := by
  simp only [productTotalOldAdjacentBandIso, Iso.trans_hom, Category.assoc,
    productTotalOldAdjacentNativeQuotientIso_π_hom_assoc,
    productTotalTailIntervalQuotientIso_π_hom]

/-- The old quotient, original single band and translated physical row form one cochain chart. -/
def productTotalOldAdjacentTranslatedViaBandIso (p : ℕ) :
    cokernel (old p) ≅ (M.resolutionLayerTranslatedRow (p : ℤ)).unop :=
  productTotalOldAdjacentBandIso M hneg p ≪≫ productTotalNativeBandTranslatedRowIso M hneg p

/-- The composed band reader retains the original total coordinate in every degree. -/
theorem productTotalOldAdjacentTranslatedViaBandIso_projection (p : ℕ) (n : ℤ) :
    (cokernel.π (old p)).f n ≫
        (productTotalOldAdjacentTranslatedViaBandIso M hneg p).hom.f n =
      (M.dualResolutionTailInclusion (p : ℤ)).f n ≫ productTotalNatProjection M n p := by
  have h := congrArg (fun f => f.f n)
    (productTotalOldAdjacentBandIso_π_hom M hneg p)
  have h' := congrArg (fun f => f ≫ (productTotalNativeBandTranslatedRowIso M hneg p).hom.f n) h
  have hι := congrArg (fun f => f.f n ≫ productTotalNatProjection M n p)
    (productTotalTailModelIso_hom_ι M hneg (p : ℤ))
  calc
    _ = (productTotalTailModelIso M hneg (p : ℤ)).hom.f n ≫
        (kernel.ι (productTotalTailPrefixProjection M hneg (p : ℤ))).f n ≫
        productTotalNatProjection M n p := by
      simpa only [productTotalOldAdjacentTranslatedViaBandIso, Iso.trans_hom,
        HomologicalComplex.comp_f, productTotalNativeBandTranslatedRowIso_hom_f,
        HomologicalComplex.countableProductBandProjection_f,
        HomologicalComplex.countableProductBandProjectionComponent, Category.assoc,
        Pi.finiteBandProjection_π, productTotalNatTermIso_hom_π,
        productTotalAdjacentBandIndex, productTotalTailPrefixProjection] using h'
    _ = _ := by
      simpa only [HomologicalComplex.comp_f, Category.assoc] using hι

/-- The actual computed-band reader is exactly the existing original quotientTranslatedIso. -/
theorem productTotalOldAdjacentTranslatedViaBandIso_eq (p : ℕ) :
    productTotalOldAdjacentTranslatedViaBandIso M hneg p =
      ResolutionProductTailCoefficient.quotientTranslatedIso M (p : ℤ) := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_epi ((cokernel.π (old p)).f n)).1
  rw [productTotalOldAdjacentTranslatedViaBandIso_projection,
    ResolutionProductTailCoefficient.quotientTranslated_projection]
  simpa only [productTotalNatProjection] using
    productTotalTailInclusion_projection M (p : ℤ) (n - (p : ℤ)) (p : ℤ) n (by omega)

end HomologicalComplex₂

