/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalAdjacentSpectralDelta
public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Tactic

/-! # Phase normalization of the native adjacent-column differential -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "A" p => productTotalOneBand M hneg p
local notation "L" p => productTotalOriginalColumn M p
local notation "e" p n => productTotalOneBandTermIso M hneg p n
local notation "φ" p => productTotalNativeBandColumnShiftIso M hneg p

/-- The original vertical sign cancels the change between the two adjacent column phases. -/
theorem productTotalColumnPhase_vertical (p : ℕ) (q : ℤ) :
    q.negOnePow * (((p + 1 : ℕ) : ℤ) * q).negOnePow = ((p : ℤ) * q).negOnePow := by
  rw [← Int.negOnePow_add]
  have h : q + ((p + 1 : ℕ) : ℤ) * q = (p : ℤ) * q + 2 * q := by
    push_cast
    ring
  rw [h, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

/-- The phase-corrected one-column short complex is the original column short complex
in its original integer degree. -/
def productTotalOneBandColumnShortComplexIso (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).sc n ≅ (L p).sc q :=
  (shortComplexFunctor C (.up ℤ) n).mapIso (φ p) ≪≫
    (CochainComplex.shiftShortComplexFunctorIso C (-(p : ℤ)) n q (by omega)).app (L p)

/-- Its middle component is the original product coordinate with phase `(-1)^(p*q)`. -/
theorem productTotalOneBandColumnShortComplexIso_τ₂
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom.τ₂ =
      ((p : ℤ) * q).negOnePow • ((e p n).hom ≫ ((L p).XIsoOfEq hn).hom) := by
  subst q
  simp [productTotalOneBandColumnShortComplexIso, productTotalNativeBandColumnShiftIso_hom_f,
    productTotalBandColumnComponentIso, CochainComplex.shiftShortComplexFunctorIso,
    CochainComplex.shiftShortComplexFunctor', CochainComplex.shiftFunctorObjXIso,
    productTotalOneBandTermIso, Pi.finiteBandOneCoordinateIso, productUniqueIso_hom,
    productTotalAdjacentBandIndex, sub_eq_add_neg, Category.assoc]

/-- The original one-column cycles identify with the original column cycles in degree `q`. -/
def productTotalOneBandColumnCyclesIso (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).cycles n ≅ (L p).cycles q :=
  (ShortComplex.cyclesFunctor C).mapIso
    (productTotalOneBandColumnShortComplexIso M hneg p n q hn)

/-- The cycle isomorphism retains the middle component of the original short-complex chart. -/
@[reassoc (attr := simp)]
theorem productTotalOneBandColumnCyclesIso_iCycles
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫ (L p).iCycles q =
      (A p).iCycles n ≫
        (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom.τ₂ :=
  ShortComplex.cyclesMap_i (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom

/-- The actual native shift-homology reader is the same cycle chart followed by homology. -/
theorem productTotalOneBandColumnCyclesIso_homologyπ
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).homologyπ n ≫ homologyMap (φ p).hom n ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n q (by omega)).app (L p)).hom =
      (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫ (L p).homologyπ q := by
  have he : ShortComplex.homologyMap
      (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom =
      homologyMap (φ p).hom n ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n q (by omega)).app (L p)).hom := by
    dsimp only [productTotalOneBandColumnShortComplexIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [ShortComplex.homologyMap_comp, CochainComplex.ShiftSequence.shiftIso_hom_app]
  rw [← he]
  exact ShortComplex.homologyπ_naturality
    (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom

/-- The original vertical entry intertwines the actual adjacent middle phase components. -/
theorem productTotalColumnPhase_vertical_middle
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (e p n).hom ≫ productTotalNatVertical M n p ≫ (e (p + 1) (n + 1)).inv ≫
        (productTotalOneBandColumnShortComplexIso M hneg (p + 1) (n + 1) q
          (by omega)).hom.τ₂ =
      (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom.τ₂ ≫
        (productTotalResolutionColumnMap M p).f q := by
  rw [productTotalOneBandColumnShortComplexIso_τ₂,
    productTotalOneBandColumnShortComplexIso_τ₂]
  subst q
  simp [productTotalNatVertical, productTotalResolutionColumnMap, productTotalResolutionColumn,
    productTotalOriginalColumn, productTotalNatFamily, Nat.cast_add, Nat.cast_one,
    add_sub_add_right, Linear.comp_units_smul, Linear.units_smul_comp, smul_smul,
    productTotalColumnPhase_vertical, Category.assoc]

/-- The actual adjacent boundary cycle becomes the original resolution-direction cycle map. -/
theorem productTotalAdjacentBoundaryCycle_phase
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    productTotalAdjacentBoundaryCycle M hneg p n ≫
        (productTotalOneBandColumnCyclesIso M hneg (p + 1) (n + 1) q (by omega)).hom =
      (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫
        cyclesMap (productTotalResolutionColumnMap M p) q := by
  apply (cancel_mono ((L (p + 1)).iCycles q)).1
  calc
    (productTotalAdjacentBoundaryCycle M hneg p n ≫
        (productTotalOneBandColumnCyclesIso M hneg (p + 1) (n + 1) q (by omega)).hom) ≫
          (L (p + 1)).iCycles q =
        productTotalAdjacentBoundaryCycle M hneg p n ≫ (A (p + 1)).iCycles (n + 1) ≫
          (productTotalOneBandColumnShortComplexIso M hneg (p + 1) (n + 1) q
            (by omega)).hom.τ₂ := by simp only [Category.assoc,
              productTotalOneBandColumnCyclesIso_iCycles]
    _ = productTotalAdjacentBoundaryRepresentative M hneg p n ≫
        (productTotalOneBandColumnShortComplexIso M hneg (p + 1) (n + 1) q
          (by omega)).hom.τ₂ := by simp [productTotalAdjacentBoundaryCycle, Category.assoc]
    _ = (A p).iCycles n ≫
        (productTotalOneBandColumnShortComplexIso M hneg p n q hn).hom.τ₂ ≫
          (productTotalResolutionColumnMap M p).f q := by
      simpa only [productTotalAdjacentBoundaryRepresentative, Category.assoc] using
        congrArg (fun f => (A p).iCycles n ≫ f)
          (productTotalColumnPhase_vertical_middle M hneg p n q hn)
    _ = ((productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫
        cyclesMap (productTotalResolutionColumnMap M p) q) ≫ (L (p + 1)).iCycles q := by
      simp only [Category.assoc, cyclesMap_i, productTotalOneBandColumnCyclesIso_iCycles_assoc]

/-- The actual adjacent-band boundary is the original resolution-direction homology map
under the native phase-corrected column and shift readers. -/
theorem productTotalAdjacentBandBoundary_originalHomology
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).homologyπ n ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) ≫
        homologyMap (φ (p + 1)).hom (n + 1) ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-((p + 1 : ℕ) : ℤ)) (n + 1) q
          (by omega)).app (L (p + 1))).hom =
      (A p).homologyπ n ≫ homologyMap (φ p).hom n ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n q (by omega)).app (L p)).hom ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
  calc
    _ = productTotalAdjacentBoundaryCycle M hneg p n ≫ (A (p + 1)).homologyπ (n + 1) ≫
        homologyMap (φ (p + 1)).hom (n + 1) ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-((p + 1 : ℕ) : ℤ)) (n + 1) q
          (by omega)).app (L (p + 1))).hom := by
      rw [← Category.assoc, ← Category.assoc, productTotalAdjacentBand_homologyπ_δ]
    _ = productTotalAdjacentBoundaryCycle M hneg p n ≫
        (productTotalOneBandColumnCyclesIso M hneg (p + 1) (n + 1) q (by omega)).hom ≫
        (L (p + 1)).homologyπ q := by rw [productTotalOneBandColumnCyclesIso_homologyπ]
    _ = (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫
        cyclesMap (productTotalResolutionColumnMap M p) q ≫ (L (p + 1)).homologyπ q := by
      rw [← Category.assoc, productTotalAdjacentBoundaryCycle_phase]
    _ = (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫ (L p).homologyπ q ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
      rw [← homologyπ_naturality]
    _ = _ := by
      rw [← Category.assoc, ← productTotalOneBandColumnCyclesIso_homologyπ]
      simp only [Category.assoc]

/-- The actual native adjacent differential, in total degree `p+q`, retains degree `q`
in the next original column. -/
def productTotalNativeAdjacentE1RowDifferential (p : ℕ) (q : ℤ) :
    productTotalNativeE1Column M hneg p ((p : ℤ) + q) ⟶
      productTotalNativeE1Column M hneg (p + 1) (((p + 1 : ℕ) : ℤ) + q) := by
  have h : ((p : ℤ) + q) + 1 = ((p + 1 : ℕ) : ℤ) + q := by omega
  simpa only [h] using productTotalNativeAdjacentE1Differential M hneg p ((p : ℤ) + q)

/-- The native adjacent differential is the original resolution-direction homology map
under the original E-column readers. -/
theorem productTotalNativeAdjacentE1RowDifferential_originalRow (p : ℕ) (q : ℤ) :
    productTotalNativeAdjacentE1RowDifferential M hneg p q ≫
        (productTotalNativeE1ColumnOriginalRowIso M hneg (p + 1) q).hom =
      (productTotalNativeE1ColumnOriginalRowIso M hneg p q).hom ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
  have h : ((p : ℤ) + q) + 1 = ((p + 1 : ℕ) : ℤ) + q := by omega
  have hd : productTotalNativeAdjacentE1RowDifferential M hneg p q ≫
      (productTotalNativeE1ColumnBandIso M hneg (p + 1) (((p + 1 : ℕ) : ℤ) + q)).hom =
      (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).hom ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ
          ((p : ℤ) + q) (((p : ℤ) + q) + 1) (by rfl) := by
    simpa only [productTotalNativeAdjacentE1RowDifferential, h] using
      productTotalNativeAdjacentE1Differential_band M hneg p ((p : ℤ) + q)
  apply (cancel_epi ((A p).homologyπ ((p : ℤ) + q) ≫
    (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).inv)).1
  simp only [Category.assoc, productTotalNativeE1ColumnOriginalRowIso_hom]
  rw [reassoc_of% hd]
  simp only [Iso.inv_hom_id_assoc]
  simpa only [h] using
    productTotalAdjacentBandBoundary_originalHomology M hneg p ((p : ℤ) + q) q (by omega)

end HomologicalComplex₂
