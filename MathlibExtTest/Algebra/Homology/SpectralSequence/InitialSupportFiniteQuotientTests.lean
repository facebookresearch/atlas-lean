/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialFirstCoordinateSupport
public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationInfinity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Initial support and nonzero finite quotient classes

For the integer product-cancellation sequence with incoming coefficients ℤ/8,
the initial terms below first coordinate zero vanish by their cell guards.
The general support theorem identifies its top-position infinity boundaries
with boundary stage zero. The actual finite stage-zero kernel quotient has
a class with residue readout three; multiplication by two and five reads
six and seven. Forward and inverse native quotient charts retain this class.
The same sequence has zero genuine infinity term, so stabilization of its
incoming boundaries does not assert stabilization of its outgoing cycles.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.InitialSupportFiniteQuotient

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence CategoryTheory.SpectralSequence.ProductCancellation
open CategoryTheory.SpectralSequence.InitialFirstCoordinateSupport

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K" => S.page 2 le_rfl
local notation "s0" => initialPageStage S (0, 0) 0

/-- The support hypothesis is proved from the original initial-page cells. -/
theorem initial_lower_support (p q : ℤ) (hp : p < 0) : IsZero (K.X (p, q)) := by
  have hz : IsZero (ModuleCat.of ℤ (Cell ℤ (ZMod 8) 0 p q)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cell_eq_zero_of_fst_neg ℤ (ZMod 8) 0 p q hp x
  exact hz.of_iso (sequencePageTwoIso ℤ ℤ (ZMod 8) p q)

/-- The top-position boundary union is the actual zeroth boundary stage. -/
theorem top_boundariesInfinity_eq_zero_stage :
    initialPageBoundariesInfinity S (0, 0) = initialPageBoundarySubobject S (0, 0) 0 := by
  simpa [incomingStabilityOffset] using
    boundariesInfinity_eq_finite S 0 initial_lower_support 0 0

/-- The explicit initial support offset in this model is zero. -/
example : incomingStabilityOffset 0 2 0 = 0 := by
  norm_num [incomingStabilityOffset]

/-- An independent initial-page vector supported at coordinate zero. -/
def rawInitial : K.X (0, 0) :=
  topGenerator ℤ ℤ (ZMod 8) 0 0 0 (Pi.single 0 3)

def readInitial (x : K.X (0, 0)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 0 0 0 from x).1
    (PLift.up (by omega)) (PLift.up rfl) 0

/-- The class is in the original native kernel cokernel of the stage projection. -/
def finiteClass : cokernel (kernel.ι s0.proj) :=
  (initialPageStageKernelQuotientIso S (0, 0) 0).inv rawInitial

/-- Its detector uses the forward native finite quotient chart. -/
def readFinite (x : cokernel (kernel.ι s0.proj)) : ZMod 8 :=
  readInitial ((initialPageStageKernelQuotientIso S (0, 0) 0).hom x)

theorem finiteClass_forward :
    (initialPageStageKernelQuotientIso S (0, 0) 0).hom finiteClass = rawInitial := by
  change ((initialPageStageKernelQuotientIso S (0, 0) 0).inv ≫
    (initialPageStageKernelQuotientIso S (0, 0) 0).hom) rawInitial = rawInitial
  rw [Iso.inv_hom_id]

theorem finiteClass_read : readFinite finiteClass = 3 := by
  rw [readFinite, finiteClass_forward]
  simp [readInitial, rawInitial, topGenerator]

theorem finiteClass_ne_zero : finiteClass ≠ 0 := by
  intro h
  have e := finiteClass_read
  rw [h] at e
  norm_num [readFinite, readInitial] at e

/-- The inverse chart recovers the same class after its forward readout. -/
example : (initialPageStageKernelQuotientIso S (0, 0) 0).inv
    ((initialPageStageKernelQuotientIso S (0, 0) 0).hom finiteClass) = finiteClass := by
  change ((initialPageStageKernelQuotientIso S (0, 0) 0).hom ≫
    (initialPageStageKernelQuotientIso S (0, 0) 0).inv) finiteClass = finiteClass
  rw [Iso.hom_inv_id]

/-- Scalar classes are computed in the original finite cokernel, before any later page. -/
theorem readFinite_smul (c : ℤ) : readFinite (c • finiteClass) = c • (3 : ZMod 8) := by
  unfold readFinite
  change readInitial ((initialPageStageKernelQuotientIso S (0, 0) 0).hom.hom
    (c • finiteClass)) = c • (3 : ZMod 8)
  rw [(initialPageStageKernelQuotientIso S (0, 0) 0).hom.hom.map_smul,
    finiteClass_forward]
  change c • readInitial rawInitial = c • (3 : ZMod 8)
  simp [readInitial, rawInitial, topGenerator]

example : readFinite ((2 : ℤ) • finiteClass) = 6 := by
  rw [readFinite_smul]
  norm_num [zsmul_eq_mul]

example : readFinite ((5 : ℤ) • finiteClass) = 7 := by
  rw [readFinite_smul]
  norm_num [zsmul_eq_mul]

example : (2 : ℤ) • finiteClass ≠ 0 := by
  intro h
  have e := readFinite_smul 2
  rw [h] at e
  norm_num [readFinite, readInitial, zsmul_eq_mul] at e

example : IsZero (initialPageInfinity S (0, 0)) := isZero_infinity ℤ ℤ (ZMod 8) (0, 0)

end MathlibExtTest.InitialSupportFiniteQuotient
