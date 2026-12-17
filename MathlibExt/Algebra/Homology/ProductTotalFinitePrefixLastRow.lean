/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalAdjacentSpectralDelta
import Mathlib.Tactic

/-! # The original last-row map into a finite product prefix -/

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
local notation "S" => productTotalNativeSpectralObject M hneg
local notation "u" p => productTotalAdjacentUpperArrow p
local notation "v" p => productTotalAdjacentLowerArrow p

/-- The original arrow from a finite cutoff to the zero cutoff. -/
def productTotalFinitePrefixTailArrow (p : ℕ) :
    ((p : ℤ) : OrderDual ℤ) ⟶ (0 : OrderDual ℤ) :=
  homOfLE (show (0 : ℤ) ≤ (p : ℤ) by omega)

/-- The original last-column inclusion into its finite product prefix. -/
def productTotalFinitePrefixLastRow (p : ℕ) :
    productTotalOneBand M hneg p ⟶ productTotalNativeBand M hneg 0 (p + 1) := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact countableProductBandIntervalMap K X χ b a hr p (p + 1) (by omega)
    0 (p + 1) (by omega) (by omega) (le_rfl)

/-- The interval square of the last-row inclusion retains the original upper cutoff. -/
def productTotalFinitePrefixLastRowInterval (p : ℕ) :
    mk₁ (v p) ⟶ mk₁ (productTotalFinitePrefixTailArrow (p + 1)) :=
  homMk₁ (𝟙 _) (productTotalFinitePrefixTailArrow p) (by cat_disch)

/-- The native interval quotient chart carries the last-row interval square to the original
finite-prefix inclusion. -/
theorem productTotalFinitePrefixLastRow_quotient_chart (p : ℕ) :
    (productTotalTailIntervalQuotientIso M hneg (mk₁ (v p))).hom ≫
        productTotalFinitePrefixLastRow M hneg p =
      (intervalQuotientFunctor F).map (productTotalFinitePrefixLastRowInterval p) ≫
        (productTotalTailIntervalQuotientIso M hneg
          (mk₁ (productTotalFinitePrefixTailArrow (p + 1)))).hom := by
  apply (cancel_epi (cokernel.π (F.map (v p)))).1
  simp only [Category.assoc, productTotalTailIntervalQuotientIso_π_hom_assoc,
    intervalQuotientFunctor_π_map_assoc, productTotalTailIntervalQuotientIso_π_hom]
  simp [productTotalFinitePrefixLastRow, productTotalFinitePrefixLastRowInterval,
    productTotalFinitePrefixTailArrow, productTotalNativeBand, productTotalNativeTailFunctor,
    countableProductTailFunctor, countableProductBandIntervalMap_projection, Category.assoc]

/-- Homology of the actual last-row inclusion is the native interval map in the original
finite-band charts. -/
theorem productTotalFinitePrefixLastRow_homology_chart (p : ℕ) (n : ℤ) :
    homologyMap (productTotalFinitePrefixLastRow M hneg p) n =
      (productTotalTailIntervalHomologyIso M hneg n (mk₁ (v p))).inv ≫
        (S.H n).map (productTotalFinitePrefixLastRowInterval p) ≫
        (productTotalTailIntervalHomologyIso M hneg n
          (mk₁ (productTotalFinitePrefixTailArrow (p + 1)))).hom := by
  apply (cancel_epi (productTotalTailIntervalHomologyIso M hneg n (mk₁ (v p))).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => (homologyFunctor C (.up ℤ) n).map f)
    (productTotalFinitePrefixLastRow_quotient_chart M hneg p)
  simpa only [Functor.map_comp, productTotalTailIntervalHomologyIso, Functor.mapIso_hom,
    productTotalNativeSpectralObject, ofMonicComplexDiagram, homologyMap] using h

/-- The original finite-prefix boundary, transported from its native quotient short exact
sequence through the actual finite-band charts. -/
def productTotalFinitePrefixBoundary (p : ℕ) (n : ℤ) :
    (productTotalNativeBand M hneg 0 (p + 1)).homology n ⟶
      (productTotalOneBand M hneg (p + 1)).homology (n + 1) :=
  (productTotalTailIntervalHomologyIso M hneg n
      (mk₁ (productTotalFinitePrefixTailArrow (p + 1)))).inv ≫
    S.δ (u p) (productTotalFinitePrefixTailArrow (p + 1)) n (n + 1) (by rfl) ≫
    (productTotalTailIntervalHomologyIso M hneg (n + 1) (mk₁ (u p))).hom

/-- Naturality of the native spectral boundary identifies the last-row finite-prefix boundary
with the original adjacent-band boundary. -/
theorem productTotalFinitePrefixLastRow_boundary (p : ℕ) (n : ℤ) :
    homologyMap (productTotalFinitePrefixLastRow M hneg p) n ≫
        productTotalFinitePrefixBoundary M hneg p n =
      (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) := by
  have h := S.δ_naturality (u p) (v p) (u p) (productTotalFinitePrefixTailArrow (p + 1))
    (𝟙 (mk₁ (u p))) (productTotalFinitePrefixLastRowInterval p) n (n + 1)
    (by simp [productTotalFinitePrefixLastRowInterval]) (by rfl)
  simp only [Functor.map_id, Category.comp_id] at h
  apply (cancel_epi (productTotalTailIntervalHomologyIso M hneg n (mk₁ (v p))).hom).1
  simp only [Category.assoc, productTotalFinitePrefixLastRow_homology_chart,
    productTotalFinitePrefixBoundary, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, h]
  exact productTotalAdjacentSpectralDelta M hneg p n

/-- The original last-row map followed by the finite-prefix boundary is the actual signed
vertical cycle reader. -/
theorem productTotalFinitePrefixLastRow_homologyπ_boundary (p : ℕ) (n : ℤ) :
    (productTotalOneBand M hneg p).homologyπ n ≫
        homologyMap (productTotalFinitePrefixLastRow M hneg p) n ≫
        productTotalFinitePrefixBoundary M hneg p n =
      productTotalAdjacentBoundaryCycle M hneg p n ≫
        (productTotalOneBand M hneg (p + 1)).homologyπ (n + 1) := by
  rw [productTotalFinitePrefixLastRow_boundary]
  exact productTotalAdjacentBand_homologyπ_δ M hneg p n

end HomologicalComplex₂
