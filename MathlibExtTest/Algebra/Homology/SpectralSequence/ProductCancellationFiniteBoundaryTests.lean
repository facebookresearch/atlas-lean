/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationInfinity
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonzero incoming boundaries in the product-cancellation infinity term

Take the integer product-cancellation sequence with outgoing module ℤ and
incoming module ℤ/8. The page-two vector supported at top coordinate zero
has incoming boundary one at (2,-1). Its cycle lift belongs to the first
recursive stage, and the stage projection is zero because that position
has disappeared on page three. The same boundary maps into both genuine
infinity boundaries and infinity cycles, with its original nonzero readout.

The infinity quotient kills this representative through its cokernel
projection. Integer scalar maps retain the readouts two, three and five
before quotienting, although every resulting infinity class is zero.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ProductCancellationFiniteBoundary

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence CategoryTheory.SpectralSequence.ProductCancellation

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K" => S.page 2 le_rfl
local notation "s" => initialPageStage S (2, -1) 1
local notation "B1" => initialPageBoundarySubobject S (2, -1) 1
local notation "Binf" => initialPageBoundariesInfinity S (2, -1)
local notation "Zinf" => initialPageCyclesInfinity S (2, -1)

local instance : Mono s.incl := s.mono_incl

/-- The independent initial-page top vector, before taking its differential. -/
def rawTop : K.X (0, 0) :=
  topGenerator ℤ ℤ (ZMod 8) 0 0 0 (Pi.single 0 1)

/-- The incoming boundary is the differential of that same original vector. -/
def rawBoundary : K.X (2, -1) := K.d (0, 0) (2, -1) rawTop

/-- The residue coordinate in the incoming top summand at (2,-1). -/
def readBoundary (x : K.X (2, -1)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 0 2 (-1) from x).2.2.2
    (PLift.up (by omega)) (PLift.up (by omega))

theorem rawBoundary_read : readBoundary rawBoundary = 1 := by
  change readBoundary ((page ℤ ℤ (ZMod 8) 0).d (0, 0) (2, -1)
    (topGenerator ℤ ℤ (ZMod 8) 0 0 0 (Pi.single 0 1))) = 1
  rw [page_d_next, differential_topGenerator]
  simp [readBoundary, incomingTopGenerator]

theorem rawBoundary_ne_zero : rawBoundary ≠ 0 := by
  intro h
  have e := rawBoundary_read
  rw [h] at e
  norm_num [readBoundary] at e

theorem incoming_d_ne_zero : K.d (0, 0) (2, -1) ≠ 0 := by
  intro h
  apply rawBoundary_ne_zero
  simp [rawBoundary, h]

/-- The native cycle lift uses the consecutive-differential equation of K. -/
def boundaryCyclesMap : K.X (0, 0) ⟶ K.cycles (2, -1) :=
  K.liftCycles (i := (2, -1)) (K.d (0, 0) (2, -1)) (4, -2)
    (page_next 0 2 (-1)) (K.d_comp_d (0, 0) (2, -1) (4, -2))

theorem boundaryCyclesMap_incl :
    boundaryCyclesMap ≫ K.iCycles (2, -1) = K.d (0, 0) (2, -1) :=
  K.liftCycles_i (i := (2, -1)) (K.d (0, 0) (2, -1)) (4, -2)
    (page_next 0 2 (-1)) (K.d_comp_d (0, 0) (2, -1) (4, -2))

/-- The same boundary cycle, in the actual first recursive stage. -/
def firstStageBoundaryMap : K.X (0, 0) ⟶ s.obj :=
  boundaryCyclesMap ≫ (initialPageStageOneCyclesIso S (2, -1)).inv

theorem firstStageBoundaryMap_incl :
    firstStageBoundaryMap ≫ s.incl = K.d (0, 0) (2, -1) := by
  rw [firstStageBoundaryMap, Category.assoc,
    ← initialPageStageOneCyclesIso_incl S (2, -1)]
  simp only [Iso.inv_hom_id_assoc]
  exact boundaryCyclesMap_incl

theorem firstStageBoundaryMap_ne_zero : firstStageBoundaryMap ≠ 0 := by
  intro h
  apply incoming_d_ne_zero
  rw [← firstStageBoundaryMap_incl, h, zero_comp]

/-- The original position is zero on the third page, by its four cell guards. -/
theorem pageThreeTarget_isZero : IsZero ((S.page 3 (by omega)).X (2, -1)) := by
  have hz : IsZero (ModuleCat.of ℤ (Cell ℤ (ZMod 8) 1 2 (-1))) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cell_eq_zero_lower_late ℤ (ZMod 8) 1 2 (-1)
      (by omega) (by omega) (by omega) x
  exact hz.of_iso (pageAtXIso ℤ ℤ (ZMod 8) 3 (by omega) (2, -1))

theorem firstStageBoundaryMap_proj : firstStageBoundaryMap ≫ s.proj = 0 :=
  pageThreeTarget_isZero.eq_zero_of_tgt _

/-- The first-stage kernel represents the original incoming boundary subobject. -/
def firstBoundaryMap : K.X (0, 0) ⟶ (B1 : ModuleCat ℤ) :=
  kernel.lift s.proj firstStageBoundaryMap firstStageBoundaryMap_proj ≫
    (Subobject.underlyingIso (kernel.ι s.proj ≫ s.incl)).inv

theorem firstBoundaryMap_arrow : firstBoundaryMap ≫ B1.arrow = K.d (0, 0) (2, -1) := by
  dsimp only [firstBoundaryMap, initialPageBoundarySubobject]
  rw [Category.assoc, Subobject.underlyingIso_arrow, ← Category.assoc,
    kernel.lift_ι, firstStageBoundaryMap_incl]

private theorem firstBoundary_le_infinity : B1 ≤ Binf := by
  change initialPageBoundarySubobject S (2, -1) 1 ≤
    ⨆ k, initialPageBoundarySubobject S (2, -1) k
  exact le_iSup (fun k => initialPageBoundarySubobject S (2, -1) k) 1

/-- Inclusion of that finite incoming boundary into the genuine boundary union. -/
def boundaryInfinityMap : K.X (0, 0) ⟶ (Binf : ModuleCat ℤ) :=
  firstBoundaryMap ≫ Subobject.ofLE B1 Binf (by exact firstBoundary_le_infinity)

theorem boundaryInfinityMap_arrow :
    boundaryInfinityMap ≫ Binf.arrow = K.d (0, 0) (2, -1) := by
  rw [boundaryInfinityMap, Category.assoc, Subobject.ofLE_arrow, firstBoundaryMap_arrow]

/-- The original incoming boundary is also a genuine infinity-cycle representative. -/
def cycleInfinityMap : K.X (0, 0) ⟶ (Zinf : ModuleCat ℤ) :=
  boundaryInfinityMap ≫ Subobject.ofLE Binf Zinf
    (initialPageBoundariesInfinity_le_cycles S (2, -1))

theorem cycleInfinityMap_arrow :
    cycleInfinityMap ≫ Zinf.arrow = K.d (0, 0) (2, -1) := by
  rw [cycleInfinityMap, Category.assoc, Subobject.ofLE_arrow, boundaryInfinityMap_arrow]

/-- The same representative maps to the actual infinity cokernel. -/
def incomingInfinityClassMap : K.X (0, 0) ⟶ initialPageInfinity S (2, -1) :=
  cycleInfinityMap ≫ cokernel.π (Subobject.ofLE Binf Zinf
    (initialPageBoundariesInfinity_le_cycles S (2, -1)))

theorem incomingInfinityClassMap_zero : incomingInfinityClassMap = 0 := by
  dsimp only [incomingInfinityClassMap, cycleInfinityMap]
  rw [Category.assoc, cokernel.condition, comp_zero]

/-- The representative in the genuine boundary union. -/
def boundaryInfinityValue : (Binf : ModuleCat ℤ) := boundaryInfinityMap rawTop

/-- The same representative in the genuine cycle intersection. -/
def cycleInfinityValue : (Zinf : ModuleCat ℤ) := cycleInfinityMap rawTop

theorem boundaryInfinityValue_read : readBoundary (Binf.arrow boundaryInfinityValue) = 1 := by
  change readBoundary ((boundaryInfinityMap ≫ Binf.arrow) rawTop) = 1
  rw [boundaryInfinityMap_arrow]
  exact rawBoundary_read

theorem cycleInfinityValue_read : readBoundary (Zinf.arrow cycleInfinityValue) = 1 := by
  change readBoundary ((cycleInfinityMap ≫ Zinf.arrow) rawTop) = 1
  rw [cycleInfinityMap_arrow]
  exact rawBoundary_read

theorem boundaryInfinity_arrow_ne_zero : Binf.arrow ≠ 0 := by
  intro h
  apply incoming_d_ne_zero
  rw [← boundaryInfinityMap_arrow, h, comp_zero]

theorem cycleInfinity_arrow_ne_zero : Zinf.arrow ≠ 0 := by
  intro h
  apply incoming_d_ne_zero
  rw [← cycleInfinityMap_arrow, h, comp_zero]

theorem boundaryInfinityValue_ne_zero : boundaryInfinityValue ≠ 0 := by
  intro h
  have e := boundaryInfinityValue_read
  rw [h] at e
  norm_num [readBoundary] at e

theorem cycleInfinityValue_ne_zero : cycleInfinityValue ≠ 0 := by
  intro h
  have e := cycleInfinityValue_read
  rw [h] at e
  norm_num [readBoundary] at e

/-- Integer multiplication on the genuine boundary object. -/
def boundaryScalar (c : ℤ) : (Binf : ModuleCat ℤ) ⟶ (Binf : ModuleCat ℤ) := c • 𝟙 _

/-- Integer multiplication on the original start-page source. -/
def sourceScalar (c : ℤ) : K.X (0, 0) ⟶ K.X (0, 0) := c • 𝟙 _

/-- Integer multiplication on the actual first recursive stage. -/
def firstStageScalar (c : ℤ) : s.obj ⟶ s.obj := c • 𝟙 _

theorem firstStageBoundaryMap_scalar (c : ℤ) :
    firstStageBoundaryMap ≫ firstStageScalar c = sourceScalar c ≫ firstStageBoundaryMap := by
  simp only [firstStageScalar, sourceScalar, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

theorem boundaryScalar_apply (c : ℤ) (x : (Binf : ModuleCat ℤ)) :
    boundaryScalar c x = c • x := by
  change (c • (𝟙 (Binf : ModuleCat ℤ))).hom x = c • x
  simp

/-- The original incoming-boundary map commutes with the literal source scalar. -/
theorem boundaryInfinityMap_scalar (c : ℤ) :
    boundaryInfinityMap ≫ boundaryScalar c = sourceScalar c ≫ boundaryInfinityMap := by
  simp only [boundaryScalar, sourceScalar, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

theorem boundaryScalar_comp (c d : ℤ) : boundaryScalar c ≫ boundaryScalar d =
    boundaryScalar (c * d) := by
  simp only [boundaryScalar, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.comp_id, smul_smul]

/-- Scalar readouts are taken before the boundary is killed by the infinity quotient. -/
theorem boundaryScalar_read (c : ℤ) :
    readBoundary (Binf.arrow (boundaryScalar c boundaryInfinityValue)) = (c : ZMod 8) := by
  rw [boundaryScalar_apply]
  change readBoundary (Binf.arrow.hom (c • boundaryInfinityValue)) = (c : ZMod 8)
  rw [Binf.arrow.hom.map_smul]
  have h : Binf.arrow boundaryInfinityValue = rawBoundary := by
    change (boundaryInfinityMap ≫ Binf.arrow) rawTop = rawBoundary
    rw [boundaryInfinityMap_arrow]
    rfl
  rw [h]
  change c • readBoundary rawBoundary = (c : ZMod 8)
  rw [rawBoundary_read]
  simp [zsmul_eq_mul]

theorem sourceScalar_class_zero (c : ℤ) : sourceScalar c ≫ incomingInfinityClassMap = 0 := by
  rw [incomingInfinityClassMap_zero, comp_zero]

example : readBoundary (Binf.arrow (boundaryScalar 2 boundaryInfinityValue)) = 2 :=
  boundaryScalar_read 2

example : readBoundary (Binf.arrow (boundaryScalar 3 boundaryInfinityValue)) = 3 :=
  boundaryScalar_read 3

example : readBoundary (Binf.arrow (boundaryScalar 5 boundaryInfinityValue)) = 5 :=
  boundaryScalar_read 5

example : boundaryScalar 3 ≫ boundaryScalar 5 = boundaryScalar 15 := by
  simpa using boundaryScalar_comp 3 5

example : readBoundary (Binf.arrow (boundaryScalar 15 boundaryInfinityValue)) = 7 := by
  rw [boundaryScalar_read]
  norm_num

example : boundaryScalar 2 boundaryInfinityValue ≠ 0 := by
  intro h
  have e := boundaryScalar_read 2
  rw [h] at e
  norm_num [readBoundary] at e

example : (incomingInfinityClassMap rawTop : initialPageInfinity S (2, -1)) = 0 := by
  rw [incomingInfinityClassMap_zero]

example : IsZero (initialPageInfinity S (2, -1)) := isZero_infinity ℤ ℤ (ZMod 8) (2, -1)

end MathlibExtTest.ProductCancellationFiniteBoundary
