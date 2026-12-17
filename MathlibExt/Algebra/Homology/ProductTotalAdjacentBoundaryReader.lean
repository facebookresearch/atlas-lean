/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalAdjacentBandMaps
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic

/-! # The original cycle representative of an adjacent-band boundary -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "A" p => productTotalOneBand M hneg p
local notation "B" p => productTotalAdjacentTwoBand M hneg p
local notation "e" p n => productTotalOneBandTermIso M hneg p n
local notation "t" p n => productTotalAdjacentTwoBandTermIso M hneg p n

/-- The canonical projection retains the original left coordinate. -/
theorem productTotalAdjacentBandProjection_coordinate (p : ℕ) (n : ℤ) :
    (productTotalAdjacentBandProjection M hneg p).f n ≫ (e p n).hom =
      Pi.π _ (Pi.finiteBandTwoLeft p) := by
  have h := congrArg (fun f => f.f n) (productTotalAdjacentBandProjection_matrix M hneg p)
  simpa [HomologicalComplex.comp_f, productTotalOneBandColumnIso,
    productTotalOneBandTermIso, productTotalAdjacentTwoBandMatrixIso,
    productTotalAdjacentTwoBandColumnTermIso, productTotalAdjacentTwoBandTermIso,
    CochainComplex.twoColumnTranslationEmbedding, CochainComplex.twoColumnFst,
    Category.assoc] using h

/-- Lift an original left-column cycle through the actual two-coordinate term isomorphism. -/
def productTotalAdjacentUpperCycleLift (p : ℕ) (n : ℤ) : (A p).cycles n ⟶ (B p).X n :=
  (A p).iCycles n ≫ (e p n).hom ≫ biprod.inl ≫ (t p n).inv

/-- The upper-cycle lift has its original left coordinate. -/
@[reassoc (attr := simp)]
theorem productTotalAdjacentUpperCycleLift_left (p : ℕ) (n : ℤ) :
    productTotalAdjacentUpperCycleLift M hneg p n ≫ Pi.π _ (Pi.finiteBandTwoLeft p) =
      (A p).iCycles n ≫ (e p n).hom := by
  rw [← Pi.finiteBandTwoBiproductIso_hom_fst (productTotalNatFamily M n) p]
  simp [productTotalAdjacentUpperCycleLift, productTotalAdjacentTwoBandTermIso, Category.assoc]

/-- The upper-cycle lift has zero original right coordinate. -/
@[reassoc (attr := simp)]
theorem productTotalAdjacentUpperCycleLift_right (p : ℕ) (n : ℤ) :
    productTotalAdjacentUpperCycleLift M hneg p n ≫ Pi.π _ (Pi.finiteBandTwoRight p) = 0 := by
  rw [← Pi.finiteBandTwoBiproductIso_hom_snd (productTotalNatFamily M n) p]
  simp [productTotalAdjacentUpperCycleLift, productTotalAdjacentTwoBandTermIso, Category.assoc]

/-- The upper-cycle lift projects to the given original cycle. -/
theorem productTotalAdjacentUpperCycleLift_projection (p : ℕ) (n : ℤ) :
    productTotalAdjacentUpperCycleLift M hneg p n ≫
      (productTotalAdjacentBandProjection M hneg p).f n = (A p).iCycles n := by
  apply (cancel_mono (e p n).hom).1
  simp only [Category.assoc, productTotalAdjacentBandProjection_coordinate,
    productTotalAdjacentUpperCycleLift_left]

/-- The original horizontal differential vanishes on a one-column cycle. -/
theorem productTotalOneBandCycle_horizontal (p : ℕ) (n : ℤ) :
    (A p).iCycles n ≫ (e p n).hom ≫ productTotalNatHorizontal M n p = 0 := by
  change (A p).iCycles n ≫ Pi.π _ (Pi.finiteBandOneIndex p) ≫
    productTotalNatHorizontal M n p = 0
  rw [← productTotalOneBand_d_column]
  simp

/-- The original vertical entry is the right-column boundary representative. -/
def productTotalAdjacentBoundaryRepresentative (p : ℕ) (n : ℤ) :
    (A p).cycles n ⟶ (A (p + 1)).X (n + 1) :=
  (A p).iCycles n ≫ (e p n).hom ≫ productTotalNatVertical M n p ≫ (e (p + 1) (n + 1)).inv

/-- The representative is exactly the differential of the original lifted upper cycle. -/
theorem productTotalAdjacentBoundaryRepresentative_inclusion (p : ℕ) (n : ℤ) :
    productTotalAdjacentBoundaryRepresentative M hneg p n ≫
        (productTotalAdjacentBandInclusion M hneg p).f (n + 1) =
      productTotalAdjacentUpperCycleLift M hneg p n ≫ (B p).d n (n + 1) := by
  apply (cancel_mono (t p (n + 1)).hom).1
  apply biprod.hom_ext
  · simp only [Category.assoc, productTotalAdjacentTwoBandTermIso,
      Pi.finiteBandTwoBiproductIso_hom_fst]
    rw [productTotalAdjacentBandInclusion_left, comp_zero,
      productTotalAdjacentTwoBand_d_left, ← Category.assoc,
      productTotalAdjacentUpperCycleLift_left]
    simpa only [Category.assoc] using (productTotalOneBandCycle_horizontal M hneg p n).symm
  · simp only [Category.assoc, productTotalAdjacentTwoBandTermIso,
      Pi.finiteBandTwoBiproductIso_hom_snd]
    rw [productTotalAdjacentBandInclusion_right, productTotalAdjacentTwoBand_d_right,
      Preadditive.comp_add]
    simp only [← Category.assoc, productTotalAdjacentUpperCycleLift_right,
      productTotalAdjacentUpperCycleLift_left, zero_comp, zero_add]
    simp [productTotalAdjacentBoundaryRepresentative, productTotalOneBandTermIso,
      Pi.finiteBandOneCoordinateIso, Category.assoc]

/-- The boundary representative is a cycle in the actual right one-column band. -/
theorem productTotalAdjacentBoundaryRepresentative_isCycle (p : ℕ) (n : ℤ) :
    productTotalAdjacentBoundaryRepresentative M hneg p n ≫
      (A (p + 1)).d (n + 1) (n + 2) = 0 := by
  haveI : Mono (productTotalAdjacentBandInclusion M hneg p) :=
    (productTotalAdjacentBandShortComplex_shortExact M hneg p).mono_f
  haveI : Mono ((productTotalAdjacentBandInclusion M hneg p).f (n + 2)) := by
    change Mono ((eval C (.up ℤ) (n + 2)).map (productTotalAdjacentBandInclusion M hneg p))
    infer_instance
  apply (cancel_mono ((productTotalAdjacentBandInclusion M hneg p).f (n + 2))).1
  simp only [zero_comp, Category.assoc]
  rw [← (productTotalAdjacentBandInclusion M hneg p).comm (n + 1) (n + 2),
    ← Category.assoc, productTotalAdjacentBoundaryRepresentative_inclusion]
  simp [Category.assoc]

/-- The actual cycle induced by the original signed vertical differential. -/
def productTotalAdjacentBoundaryCycle (p : ℕ) (n : ℤ) :
    (A p).cycles n ⟶ (A (p + 1)).cycles (n + 1) :=
  (A (p + 1)).liftCycles (productTotalAdjacentBoundaryRepresentative M hneg p n) (n + 2)
    ((ComplexShape.up ℤ).next_eq' (by change (n + 1) + 1 = n + 2; omega))
    (productTotalAdjacentBoundaryRepresentative_isCycle M hneg p n)

/-- Native `δ_eq` reads the actual adjacent-band boundary through the original cycle. -/
theorem productTotalAdjacentBand_homologyπ_δ (p : ℕ) (n : ℤ) :
    (A p).homologyπ n ≫
        (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) =
      productTotalAdjacentBoundaryCycle M hneg p n ≫ (A (p + 1)).homologyπ (n + 1) := by
  have hi : (A p).liftCycles ((A p).iCycles n) (n + 1)
      ((ComplexShape.up ℤ).next_eq' (by rfl)) (by simp) = 𝟙 ((A p).cycles n) := by
    rw [← cancel_mono ((A p).iCycles n)]
    simp
  have h := (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ_eq n (n + 1) (by rfl)
    ((A p).iCycles n) (by simp) (productTotalAdjacentUpperCycleLift M hneg p n)
    (productTotalAdjacentUpperCycleLift_projection M hneg p n)
    (productTotalAdjacentBoundaryRepresentative M hneg p n)
    (productTotalAdjacentBoundaryRepresentative_inclusion M hneg p n)
    (n + 2) ((ComplexShape.up ℤ).next_eq' (by change (n + 1) + 1 = n + 2; omega))
  simpa only [hi, Category.id_comp, productTotalAdjacentBandShortComplex,
    productTotalAdjacentBoundaryCycle] using h

end HomologicalComplex₂
