/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObject.IntegerStagePageCore
public import MathlibExt.Algebra.Homology.ProductTotalColumnPhaseBoundary
import Mathlib.Tactic

/-! # Native integer pages of the original product-total tail filtration -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

/-- Negation gives the increasing integer family of original decreasing tail cutoffs. -/
def productTotalIntegerTailStage : ℤ →o OrderDual ℤ where
  toFun i := -i
  monotone' := by intro i j hij; change -j ≤ -i; omega

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "X" => productTotalNativeSpectralObject M hneg
local notation "D" => integerStagePageCore productTotalIntegerTailStage
local notation "A" p => productTotalOneBand M hneg p
local notation "L" p => productTotalOriginalColumn M p
local notation "φ" p => productTotalNativeBandColumnShiftIso M hneg p

/-- The native spectral sequence of the original tail diagram, with its earned
full-integer spectral-sequence condition. -/
abbrev productTotalNativeIntegerSpectralSequence := X.spectralSequence D

local notation "S" => productTotalNativeIntegerSpectralSequence M hneg

/-- The actual first-page object is the homology of the original one-column band. -/
def productTotalNativeFirstPageColumnBandIso (p : ℕ) (q : ℤ) :
    ((S.page 1).X ((p : ℤ), q)) ≅ (A p).homology ((p : ℤ) + q) :=
  X.spectralSequenceFirstPageXIso D ((p : ℤ), q)
      (((p + 1 : ℕ) : ℤ) : OrderDual ℤ) ((p : ℤ) : OrderDual ℤ)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      ((p : ℤ) + q) rfl ≪≫
    productTotalTailIntervalHomologyIso M hneg ((p : ℤ) + q)
      (mk₁ (productTotalAdjacentLowerArrow p))

/-- The actual first-page differential has the native adjacent-band boundary in the
original one-column charts. -/
theorem productTotalNativeFirstPage_d_band (p : ℕ) (q : ℤ) :
    (S.page 1).d ((p : ℤ), q) (((p + 1 : ℕ) : ℤ), q) ≫
        (productTotalNativeFirstPageColumnBandIso M hneg (p + 1) q).hom =
      (productTotalNativeFirstPageColumnBandIso M hneg p q).hom ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ
          ((p : ℤ) + q) (((p + 1 : ℕ) : ℤ) + q) (by change (p : ℤ) + q + 1 = _; omega) := by
  have hstep : ((p : ℤ) + q) + 1 = ((p + 1 : ℕ) : ℤ) + q := by omega
  have hpq : (ComplexShape.up' (⟨1, 0⟩ : ℤ × ℤ)).Rel
      ((p : ℤ), q) (((p + 1 : ℕ) : ℤ), q) := by
    change ((p : ℤ), q) + (1, 0) = (((p + 1 : ℕ) : ℤ), q)
    ext <;> simp
  have hd := X.spectralSequence_first_page_d_eq D
    ((p : ℤ), q) (((p + 1 : ℕ) : ℤ), q) hpq
    (((p + 2 : ℕ) : ℤ) : OrderDual ℤ) (((p + 1 : ℕ) : ℤ) : OrderDual ℤ)
    ((p : ℤ) : OrderDual ℤ)
    (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
    (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
    (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
    ((p : ℤ) + q) (((p + 1 : ℕ) : ℤ) + q) rfl hstep
  have hδ := productTotalAdjacentSpectralDelta M hneg p ((p : ℤ) + q)
  rw [hstep] at hδ
  calc
    _ = (X.spectralSequenceFirstPageXIso D ((p : ℤ), q)
        (((p + 1 : ℕ) : ℤ) : OrderDual ℤ) ((p : ℤ) : OrderDual ℤ)
        (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
        (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
        ((p : ℤ) + q) rfl).hom ≫
        X.δ (productTotalAdjacentUpperArrow p) (productTotalAdjacentLowerArrow p)
          ((p : ℤ) + q) (((p + 1 : ℕ) : ℤ) + q) hstep ≫
        (productTotalTailIntervalHomologyIso M hneg (((p + 1 : ℕ) : ℤ) + q)
          (mk₁ (productTotalAdjacentUpperArrow p))).hom := by
      simp only [productTotalNativeFirstPageColumnBandIso, Iso.trans_hom, Category.assoc]
      rw [hd]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [hδ]
      simp only [productTotalNativeFirstPageColumnBandIso, Iso.trans_hom, Category.assoc]

/-- The actual first-page object reads the homology of the original horizontal column. -/
def productTotalNativeFirstPageOriginalRowIso (p : ℕ) (q : ℤ) :
    (S.page 1).X ((p : ℤ), q) ≅ (L p).homology q :=
  productTotalNativeFirstPageColumnBandIso M hneg p q ≪≫
    (homologyFunctor C (.up ℤ) ((p : ℤ) + q)).mapIso (φ p) ≪≫
    (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) ((p : ℤ) + q) q (by omega)).app (L p)

/-- Under the original column readers, the actual native first-page differential is
the original resolution-direction homology map. -/
theorem productTotalNativeFirstPage_d_originalRow (p : ℕ) (q : ℤ) :
    (S.page 1).d ((p : ℤ), q) (((p + 1 : ℕ) : ℤ), q) ≫
        (productTotalNativeFirstPageOriginalRowIso M hneg (p + 1) q).hom =
      (productTotalNativeFirstPageOriginalRowIso M hneg p q).hom ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
  have hstep : ((p : ℤ) + q) + 1 = ((p + 1 : ℕ) : ℤ) + q := by omega
  apply (cancel_epi ((A p).homologyπ ((p : ℤ) + q) ≫
    (productTotalNativeFirstPageColumnBandIso M hneg p q).inv)).1
  simp only [productTotalNativeFirstPageOriginalRowIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (productTotalNativeFirstPage_d_band M hneg p q)]
  simp only [Iso.inv_hom_id_assoc]
  simpa only [hstep] using
    productTotalAdjacentBandBoundary_originalHomology M hneg p ((p : ℤ) + q) q (by omega)

/-- The actual second-page object is the native three-arrow interval object of the
same original tail spectral object. -/
def productTotalNativeSecondPageIntervalIso (p : ℕ) (q : ℤ) :
    (S.page 2).X ((p : ℤ), q) ≅
      X.E (productTotalAdjacentUpperArrow p) (productTotalAdjacentLowerArrow p)
        (homOfLE (show (p : ℤ) - 1 ≤ (p : ℤ) by omega))
        ((p : ℤ) + q - 1) ((p : ℤ) + q) ((p : ℤ) + q + 1) (by omega) (by rfl) := by
  simpa only [productTotalAdjacentUpperArrow, productTotalAdjacentLowerArrow] using
    X.spectralSequencePageXIso D 2 (by omega) ((p : ℤ), q)
      (((p + 2 : ℕ) : ℤ) : OrderDual ℤ) (((p + 1 : ℕ) : ℤ) : OrderDual ℤ)
      ((p : ℤ) : OrderDual ℤ) (((p : ℤ) - 1) : OrderDual ℤ)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      ((p : ℤ) + q - 1) ((p : ℤ) + q) ((p : ℤ) + q + 1) rfl (by omega) (by rfl)

end HomologicalComplex₂
