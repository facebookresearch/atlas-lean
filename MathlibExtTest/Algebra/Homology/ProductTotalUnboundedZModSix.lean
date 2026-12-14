/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ProductTotalAlternatingZModSixFixture
public import MathlibExt.Algebra.Homology.ProductTotalNatDifferential
public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public meta import Mathlib.Tactic

/-!
# A signed differential in an unbounded original product total

The first degree of the bicomplex is unrestricted. Its resolution row is the
original alternating 3/2 residue complex. A native product-fan lift constructs
the coordinate-1 input in total degree 0. The original total differential
sends it to coefficient -2 = 4 at resolution coordinate 2 in total degree 1.
The original coordinate reader distinguishes that value from the unsigned 2.

The same input lies in the actual native tail at cutoff 1. Its total readout
is retained by the kernel inclusion. The adjacent-band reader uses the native
shifted-column comparison and computes its original degree-zero phase.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.ProductTotalUnboundedZModSix

abbrev originalTotal : CochainComplex C ℤ := (grid.total (.down ℤ)).unop

local instance natFamily_products (n : ℤ) : HasProduct (productTotalNatFamily grid n) :=
  productTotalNatHasProduct grid grid_negative_second n

/-- Every original resolution cell is the corresponding extended residue term. -/
def cellIso (n : ℤ) (r : ℕ) : productTotalNatFamily grid n r ≅ A := resolutionCellIso r

/-- The specified original coordinates are the input to the native total product fan. -/
def basisFan (n : ℤ) (r₀ : ℕ) : Fan (productTotalNatFamily grid n) :=
  Fan.mk A (fun r => if r = r₀ then (cellIso n r).inv else 0)

/-- Lift the original basis coordinates using the actual total's universal property. -/
def basisMap (n : ℤ) (r₀ : ℕ) : A ⟶ originalTotal.X n :=
  (productTotalNatFanIsLimit grid grid_negative_second n).lift (basisFan n r₀)

@[reassoc]
theorem basisMap_projection (n : ℤ) (r₀ r : ℕ) :
    basisMap n r₀ ≫ productTotalNatProjection grid n r =
      if r = r₀ then (cellIso n r).inv else 0 :=
  (productTotalNatFanIsLimit grid grid_negative_second n).fac (basisFan n r₀) (Discrete.mk r)

def originalInput : originalTotal.X 0 := basisMap 0 1 (1 : R)

def inputReader : originalTotal.X 0 ⟶ A :=
  productTotalNatProjection grid 0 1 ≫ (cellIso 0 1).hom

theorem inputReader_originalInput : inputReader originalInput = 1 := by
  have h : basisMap 0 1 ≫ inputReader = 𝟙 A := by
    rw [inputReader, ← Category.assoc, basisMap_projection]
    simp only [if_pos rfl, Iso.inv_hom_id]
  exact congrArg (fun f : A ⟶ A => f (1 : R)) h

theorem originalInput_nonzero : originalInput ≠ 0 := by
  intro h
  have e := inputReader_originalInput
  rw [h, map_zero] at e
  exact (by decide : (0 : R) ≠ 1) e

theorem horizontal_zero (n : ℤ) (r : ℕ) : productTotalNatHorizontal grid n r = 0 := rfl

private theorem unop_units_smul {X Y : Cᵒᵖ} (u : ℤˣ) (f : X ⟶ Y) :
    (u • f).unop = u • f.unop := by
  change ((u : ℤ) • f).unop = (u : ℤ) • f.unop
  exact CategoryTheory.unop_zsmul _ _

/-- The vertical cell map has exactly the original first-degree sign. -/
theorem vertical_transport (n : ℤ) (r : ℕ) :
    (cellIso n r).inv ≫ productTotalNatVertical grid n r ≫ (cellIso (n + 1) (r + 1)).hom =
      (n - (r : ℤ)).negOnePow • resolutionDifferential r := by
  have h := congrArg (fun f : A ⟶ A => (n - (r : ℤ)).negOnePow • f) (resolutionInt_d r)
  simpa only [cellIso, productTotalNatVertical, productTotalNatFamily, grid, opResolution,
    HomologicalComplex.op_d, unop_units_smul, Quiver.Hom.unop_op,
    Nat.cast_add, Nat.cast_one, eqToHom_refl, Category.comp_id,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc] using h

/-- The actual total differential followed by the original resolution-2 reader. -/
def signedCoordinateMap : A ⟶ A :=
  basisMap 0 1 ≫ originalTotal.d 0 1 ≫ productTotalNatProjection grid 1 2 ≫ (cellIso 1 2).hom

theorem signedCoordinateMap_eq : signedCoordinateMap = (-2 : ℤ) • 𝟙 A := by
  have h := congrArg
    (fun f : originalTotal.X 0 ⟶ productTotalNatFamily grid 1 2 =>
      basisMap 0 1 ≫ f ≫ (cellIso 1 2).hom)
    (productTotalNatProjection_d_succ grid 0 1)
  have hb : signedCoordinateMap =
      (cellIso 0 1).inv ≫ productTotalNatVertical grid 0 1 ≫ (cellIso 1 2).hom := by
    simpa only [signedCoordinateMap, Category.assoc, Preadditive.comp_add,
      Preadditive.add_comp, horizontal_zero, comp_zero, zero_comp, zero_add,
      basisMap_projection_assoc, if_pos rfl] using h
  calc
    _ = (cellIso 0 1).inv ≫ productTotalNatVertical grid 0 1 ≫ (cellIso 1 2).hom := hb
    _ = ((0 : ℤ) - 1).negOnePow • resolutionDifferential 1 := vertical_transport 0 1
    _ = _ := by
      simp only [zero_sub, Int.negOnePow_neg, Int.negOnePow_one,
        resolutionDifferential, if_neg (by decide : (1 : ℕ) % 2 ≠ 0), residueMap]
      change (-1 : ℤ) • ((2 : ℕ) • 𝟙 A) = (-2 : ℤ) • 𝟙 A
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (-1 : ℤ) • ((2 : ℕ) • x) = (-2 : ℤ) • x
      norm_num [nsmul_eq_mul, zsmul_eq_mul]

def originalOutput : originalTotal.X 1 := originalTotal.d 0 1 originalInput

def outputReader : originalTotal.X 1 ⟶ A :=
  productTotalNatProjection grid 1 2 ≫ (cellIso 1 2).hom

theorem original_signed_output : outputReader originalOutput = (4 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) signedCoordinateMap_eq
  change outputReader originalOutput = (-2 : ℤ) • (1 : R) at h
  norm_num [zsmul_eq_mul] at h
  exact h

theorem signed_output_nonzero : outputReader originalOutput ≠ (0 : R) := by
  rw [original_signed_output]
  decide

theorem signed_output_distinguishes_unsigned : outputReader originalOutput ≠ (2 : R) := by
  rw [original_signed_output]
  decide

theorem originalOutput_nonzero : originalOutput ≠ 0 := by
  intro h
  exact signed_output_nonzero (by rw [h, map_zero])

theorem original_total_d_nonzero : originalTotal.d 0 1 ≠ 0 := by
  intro h
  apply originalOutput_nonzero
  change originalTotal.d 0 1 originalInput = 0
  rw [h]

local notation "p₁" => countableProductPrefixProjection originalTotal
  (productTotalNatFamily grid) (productTotalNatTermIso grid grid_negative_second)
  (productTotalNatDiagonal grid) (productTotalNatEarlier grid)
  (productTotalNatDifferential_rows grid grid_negative_second) 1

/-- The original coordinate-1 input has zero coordinate-0 prefix projection. -/
theorem basis_prefix_zero : basisMap 0 1 ≫ p₁.f 0 = 0 := by
  apply Pi.hom_ext
  intro k
  have hk : k.val = 0 := Nat.eq_zero_of_lt_one k.isLt
  simp only [countableProductPrefixProjection_f, Category.assoc,
    Pi.finitePrefixProjection, Pi.map'_comp_π, Category.comp_id,
    productTotalNatTermIso_hom_π, productTotalNatTermIso_hom_π_assoc, basisMap_projection,
    hk, if_neg (by decide : (0 : ℕ) ≠ 1), zero_comp]

abbrev originalTail : CochainComplex C ℤ :=
  (productTotalNativeTailFunctor grid grid_negative_second).obj (1 : OrderDual ℤ)

def tailComponentIso : originalTail.X 0 ≅ kernel (p₁.f 0) :=
  PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) 0) p₁

/-- Native kernel universality lifts the same original basis into the actual tail. -/
def tailBasisMap : A ⟶ originalTail.X 0 :=
  kernel.lift (p₁.f 0) (basisMap 0 1) basis_prefix_zero ≫ tailComponentIso.inv

theorem tailBasis_inclusion : tailBasisMap ≫ (kernel.ι p₁).f 0 = basisMap 0 1 := by
  rw [tailBasisMap, tailComponentIso, Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

def tailInput : originalTail.X 0 := tailBasisMap (1 : R)

theorem tailInput_original : (kernel.ι p₁).f 0 tailInput = originalInput :=
  congrArg (fun f : A ⟶ originalTotal.X 0 => f (1 : R)) tailBasis_inclusion

/-- The actual tail differential keeps the same original signed total readout. -/
theorem tail_signed_output :
    outputReader ((kernel.ι p₁).f 1 (originalTail.d 0 1 tailInput)) = (4 : R) := by
  have h := congrArg (fun f : originalTail.X 0 ⟶ originalTotal.X 1 => f tailInput)
    ((kernel.ι p₁).comm 0 1)
  change originalTotal.d 0 1 ((kernel.ι p₁).f 0 tailInput) =
    (kernel.ι p₁).f 1 (originalTail.d 0 1 tailInput) at h
  rw [tailInput_original] at h
  rw [← h]
  exact original_signed_output

abbrev adjacentBand : CochainComplex C ℤ :=
  productTotalNativeBand grid grid_negative_second 1 2

def bandCellIso : adjacentBand.X 0 ≅ productTotalNatFamily grid 0 1 :=
  productUniqueIso (fun k : Pi.finiteBandIndex 1 2 => productTotalNatFamily grid 0 k.1.val)

/-- The original singleton-band coordinate is formed before the shifted reader. -/
def bandBasisMap : A ⟶ adjacentBand.X 0 := (cellIso 0 1).inv ≫ bandCellIso.inv

def shiftedBandReader : adjacentBand.X 0 ⟶ A :=
  (productTotalNativeBandColumnShiftIso grid grid_negative_second 1).hom.f 0 ≫
    (CochainComplex.shiftFunctorObjXIso (productTotalOriginalColumn grid 1)
      (-1) 0 (-1) rfl).hom ≫ (resolutionCellIso 1).hom

/-- The actual native chain-reader phase at p=1,n=0 is -1. -/
theorem band_phase_map : bandBasisMap ≫ shiftedBandReader = (-1 : ℤ) • 𝟙 A := by
  simp only [bandBasisMap, shiftedBandReader, productTotalNativeBandColumnShiftIso_hom_f,
    productTotalBandColumnPhaseComponentIso, productTotalBandColumnComponentIso,
    bandCellIso, Iso.trans_hom, Iso.symm_hom, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id_assoc,
    cellIso, Iso.inv_hom_id, Category.comp_id, zero_sub,
    Int.negOnePow_neg, Int.negOnePow_one, mul_one]
  rfl

example : inputReader originalInput = 1 := inputReader_originalInput
example : outputReader originalOutput = 4 := original_signed_output
example : outputReader originalOutput ≠ 2 ∧ outputReader originalOutput ≠ 0 :=
  ⟨signed_output_distinguishes_unsigned, signed_output_nonzero⟩
example : originalTotal.d 0 1 ≠ 0 := original_total_d_nonzero
example : outputReader ((kernel.ι p₁).f 1 (originalTail.d 0 1 tailInput)) = 4 := tail_signed_output
example : shiftedBandReader (bandBasisMap (1 : R)) = (5 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) band_phase_map
  change shiftedBandReader (bandBasisMap (1 : R)) = (-1 : ℤ) • (1 : R) at h
  norm_num [zsmul_eq_mul] at h
  exact h

/-- Every first degree has the same nonzero original resolution-one cell. -/
theorem first_degree_cell_nonzero (p : ℤ) : ¬ IsZero ((grid.X p).X (1 : ℤ)) := by
  intro h
  have hz : IsZero (resolutionInt.X (1 : ℤ)) := h.unop
  have hm : (resolutionCellIso 1).hom = 0 := hz.eq_of_src _ _
  have hi : (𝟙 A) = 0 := by
    have e := congrArg (fun f : resolutionInt.X (1 : ℤ) ⟶ A =>
      (resolutionCellIso 1).inv ≫ f) hm
    simpa only [Iso.inv_hom_id, comp_zero] using e
  have he := congrArg (fun f : A ⟶ A => f (1 : R)) hi
  exact (by decide : (1 : R) ≠ 0) he

end MathlibExtTest.ProductTotalUnboundedZModSix
