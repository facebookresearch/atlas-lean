/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalAdjacentBandMaps
public import MathlibExt.Algebra.Homology.ProductTotalAdjacentBoundaryReader
public import MathlibExt.Algebra.Homology.ProductTotalTailSpectralObject
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SpectralObject.Differentials
import Mathlib.Tactic

/-! # The original adjacent-band spectral boundary -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "F" => productTotalNativeTailFunctor M hneg

/-- The original adjacent upper-tail arrow of a width-two band. -/
def productTotalAdjacentUpperArrow (p : ℕ) :
    (((p + 2 : ℕ) : ℤ) : OrderDual ℤ) ⟶ (((p + 1 : ℕ) : ℤ) : OrderDual ℤ) :=
  homOfLE (show ((p + 1 : ℕ) : ℤ) ≤ ((p + 2 : ℕ) : ℤ) by omega)

/-- The original adjacent lower-tail arrow of a width-two band. -/
def productTotalAdjacentLowerArrow (p : ℕ) :
    (((p + 1 : ℕ) : ℤ) : OrderDual ℤ) ⟶ ((p : ℤ) : OrderDual ℤ) :=
  homOfLE (show (p : ℤ) ≤ ((p + 1 : ℕ) : ℤ) by omega)

local notation "u" p => productTotalAdjacentUpperArrow p
local notation "v" p => productTotalAdjacentLowerArrow p

/-- The original quotient-triangle complex has the actual canonical three-band maps. -/
def productTotalAdjacentQuotientSequenceIso (p : ℕ) :
    intervalQuotientSequence F (mk₂ (u p) (v p)) ≅
      productTotalAdjacentBandShortComplex M hneg p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact ShortComplex.isoMk
    (productTotalTailIntervalQuotientIso M hneg (mk₁ (u p)))
    (productTotalTailIntervalQuotientIso M hneg (mk₁ (u p ≫ v p)))
    (productTotalTailIntervalQuotientIso M hneg (mk₁ (v p)))
    (by
      simp [intervalQuotientSequence, CategoryTheory.Abelian.cokernelTriangleSequence,
        productTotalAdjacentBandShortComplex, productTotalAdjacentBandInclusion,
        productTotalTailIntervalQuotientIso, productTotalNativeTailFunctor,
        countableProductTailFunctor, countableProductBandIntervalMap, Category.assoc])
    (by
      simp [intervalQuotientSequence, CategoryTheory.Abelian.cokernelTriangleSequence,
        productTotalAdjacentBandShortComplex, productTotalAdjacentBandProjection,
        productTotalTailIntervalQuotientIso, productTotalNativeTailFunctor,
        countableProductTailFunctor, countableProductBandIntervalMap, Category.assoc])

/-- The native spectral-object boundary is the actual adjacent-band short-exact boundary. -/
theorem productTotalAdjacentSpectralDelta (p : ℕ) (n : ℤ) :
    (productTotalNativeSpectralObject M hneg).δ (u p) (v p) n (n + 1) (by rfl) ≫
        homologyMap (productTotalTailIntervalQuotientIso M hneg (mk₁ (u p))).hom (n + 1) =
      homologyMap (productTotalTailIntervalQuotientIso M hneg (mk₁ (v p))).hom n ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) := by
  rw [productTotalNativeSpectralObject, ofMonicComplexDiagram_δ]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (productTotalAdjacentQuotientSequenceIso M hneg p).hom
    (intervalQuotientSequence_shortExact F
      (fun f => productTotalNativeTailFunctor_map_mono M hneg f) (mk₂ (u p) (v p)))
    (productTotalAdjacentBandShortComplex_shortExact M hneg p) n (n + 1) (by rfl)

/-- The native differential between the identity-ended adjacent column objects. -/
def productTotalNativeAdjacentE1Differential (p : ℕ) (n : ℤ) :
    productTotalNativeE1Column M hneg p n ⟶
      productTotalNativeE1Column M hneg (p + 1) (n + 1) := by
  have h₁ : (n + 1) - 1 = n := by omega
  have h₂ : (n + 1) + 1 = n + 2 := by omega
  simpa only [productTotalNativeE1Column, productTotalAdjacentTailArrow,
    productTotalAdjacentUpperArrow, productTotalAdjacentLowerArrow, h₁, h₂] using
      (productTotalNativeSpectralObject M hneg).d (𝟙 _) (u p) (𝟙 _) (v p) (𝟙 _)
        (n - 1) n (n + 1) (n + 2) (by omega) (by rfl) (by omega)

/-- Native `d_EIsoH_hom` and the quotient chart identify the differential with the actual
adjacent-band connecting morphism. -/
theorem productTotalNativeAdjacentE1Differential_band (p : ℕ) (n : ℤ) :
    productTotalNativeAdjacentE1Differential M hneg p n ≫
        (productTotalNativeE1ColumnBandIso M hneg (p + 1) (n + 1)).hom =
      (productTotalNativeE1ColumnBandIso M hneg p n).hom ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) := by
  have h₁ : (n + 1) - 1 = n := by omega
  have h₂ : (n + 1) + 1 = n + 2 := by omega
  have h := congrArg
    (fun f => f ≫ homologyMap
      (productTotalTailIntervalQuotientIso M hneg (mk₁ (u p))).hom (n + 1))
    ((productTotalNativeSpectralObject M hneg).d_EIsoH_hom (u p) (v p)
      (n - 1) n (n + 1) (n + 2) (by omega) (by rfl) (by omega))
  simp only [Category.assoc] at h
  rw [productTotalAdjacentSpectralDelta] at h
  simpa only [productTotalNativeAdjacentE1Differential, productTotalNativeE1ColumnBandIso_hom,
    productTotalAdjacentTailArrow, productTotalAdjacentUpperArrow,
    productTotalAdjacentLowerArrow, h₁, h₂, Category.assoc] using h

/-- The actual native adjacent differential has the original vertical cycle reader. -/
theorem productTotalNativeAdjacentE1Differential_cycle (p : ℕ) (n : ℤ) :
    (productTotalOneBand M hneg p).homologyπ n ≫
        (productTotalNativeE1ColumnBandIso M hneg p n).inv ≫
        productTotalNativeAdjacentE1Differential M hneg p n ≫
        (productTotalNativeE1ColumnBandIso M hneg (p + 1) (n + 1)).hom =
      productTotalAdjacentBoundaryCycle M hneg p n ≫
        (productTotalOneBand M hneg (p + 1)).homologyπ (n + 1) := by
  rw [productTotalNativeAdjacentE1Differential_band]
  simp only [Iso.inv_hom_id_assoc]
  exact productTotalAdjacentBand_homologyπ_δ M hneg p n

end HomologicalComplex₂
