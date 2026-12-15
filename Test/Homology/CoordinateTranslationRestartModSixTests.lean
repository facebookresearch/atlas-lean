/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestartNatIso
public import Test.Homology.SpectralSequenceCoordinateTranslationModSixTests
import Mathlib.Tactic

/-! # The original shifted Mod6 coefficient after actual native finite restart

Every finite restart retains the original nonzero multiplication-by-two infinity
map and its nonzero killed class. Both canonical coordinate/restart reader orders
end in the same original coefficient module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CategoryTheory.SpectralSequence.CoordinateTranslationRestartModSix

open Category Limits CoordinateTranslationModSix

/-- The actual shifted native sequence restricted to its original later pages. -/
def restartedSequence (t : ℤ × ℤ) (N : ℕ) : CohomologicalSpectralSequence C (2 + (N : ℤ)) :=
  (shiftedSequence t).restrictStart (r₁ := 2 + (N : ℤ)) (by omega)

def restartedTwoMap (t : ℤ × ℤ) (N : ℕ) : restartedSequence t N ⟶ restartedSequence t N :=
  restrictStartMap (r₁ := 2 + (N : ℤ)) (shiftedTwoMap t) (by omega)

/-- The canonical restarted readout returns the same original nonzero coefficient. -/
def restartedInfinityReadout (t : ℤ × ℤ) (N : ℕ) :
    nativeInfinityPage (restartedSequence t N) t ≅ coefficient :=
  (nativeInfinityRestrictStartIso (shiftedSequence t) t N).symm ≪≫ shiftedInfinityReadout t

/-- A restarted infinity class is the actual native restart of the original shifted class. -/
def restartedClass (t : ℤ × ℤ) (N : ℕ) (x : ZMod 6) :
    nativeInfinityPage (restartedSequence t N) t :=
  (nativeInfinityRestrictStartIso (shiftedSequence t) t N).hom.hom (shiftedClass t x)

@[simp]
theorem restartedClass_readout (t : ℤ × ℤ) (N : ℕ) (x : ZMod 6) :
    (restartedInfinityReadout t N).hom.hom (restartedClass t N x) = x := by
  have h := congrArg (fun f => f.hom (shiftedClass t x))
    (nativeInfinityRestrictStartIso (shiftedSequence t) t N).hom_inv_id
  change (nativeInfinityRestrictStartIso (shiftedSequence t) t N).inv.hom
    ((nativeInfinityRestrictStartIso (shiftedSequence t) t N).hom.hom (shiftedClass t x)) =
      shiftedClass t x at h
  change (shiftedInfinityReadout t).hom.hom _ = x
  rw [h, shiftedClass_readout]

/-- The same original scalar-two transformation is read after each actual finite restart. -/
theorem restartedInfinityTwoMap_readout (t : ℤ × ℤ) (N : ℕ) :
    nativeInfinityMap (restartedTwoMap t N) t ≫ (restartedInfinityReadout t N).hom =
      (restartedInfinityReadout t N).hom ≫ NativeInfinityModSix.scalarTwo := by
  dsimp [restartedInfinityReadout, restartedTwoMap]
  rw [← Category.assoc, nativeInfinityRestrictStartIso_inv_naturality, Category.assoc,
    shiftedInfinityTwoMap_readout, ← Category.assoc]

/-- The actual restarted map is conjugate to original multiplication by two. -/
theorem restartedInfinityTwoMap_conjugate (t : ℤ × ℤ) (N : ℕ) :
    (restartedInfinityReadout t N).inv ≫ nativeInfinityMap (restartedTwoMap t N) t ≫
        (restartedInfinityReadout t N).hom = NativeInfinityModSix.scalarTwo := by
  rw [restartedInfinityTwoMap_readout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem restartedInfinityTwoMap_ne_zero (t : ℤ × ℤ) (N : ℕ) :
    nativeInfinityMap (restartedTwoMap t N) t ≠ 0 := by
  intro h
  have hc := restartedInfinityTwoMap_conjugate t N
  rw [h, comp_zero, zero_comp] at hc
  exact NativeInfinityModSix.scalarTwo_ne_zero hc.symm

theorem restartedInfinityTwoMap_not_mono (t : ℤ × ℤ) (N : ℕ) :
    ¬ Mono (nativeInfinityMap (restartedTwoMap t N) t) := by
  intro h
  letI := h
  have hs : Mono NativeInfinityModSix.scalarTwo := by
    rw [← restartedInfinityTwoMap_conjugate t N]
    infer_instance
  exact NativeInfinityModSix.scalarTwo_not_mono hs

/-- The original class one still maps to the nonzero class two after coordinate
shift and restart. -/
theorem restarted_class_one_maps_two (t : ℤ × ℤ) (N : ℕ) :
    (restartedInfinityReadout t N).hom.hom
      ((nativeInfinityMap (restartedTwoMap t N) t).hom (restartedClass t N 1)) =
        (2 : ZMod 6) := by
  have h := congrArg (fun f => f.hom (restartedClass t N 1))
    (restartedInfinityTwoMap_readout t N)
  change (restartedInfinityReadout t N).hom.hom
      ((nativeInfinityMap (restartedTwoMap t N) t).hom (restartedClass t N 1)) =
    NativeInfinityModSix.scalarTwo.hom
      ((restartedInfinityReadout t N).hom.hom (restartedClass t N 1)) at h
  simpa only [restartedClass_readout] using h

theorem restarted_class_three_ne_zero (t : ℤ × ℤ) (N : ℕ) : restartedClass t N 3 ≠ 0 := by
  intro h
  have h₃ := restartedClass_readout t N 3
  rw [h, map_zero] at h₃
  exact (by decide : (3 : ZMod 6) ≠ 0) h₃.symm

/-- The nonzero original three-torsion remains killed by the actual restarted infinity map. -/
theorem restarted_class_three_killed (t : ℤ × ℤ) (N : ℕ) :
    (nativeInfinityMap (restartedTwoMap t N) t).hom (restartedClass t N 3) = 0 := by
  have hi := (ModuleCat.mono_iff_injective (restartedInfinityReadout t N).hom).1
    (inferInstance : Mono (restartedInfinityReadout t N).hom)
  apply hi
  have h := congrArg (fun f => f.hom (restartedClass t N 3))
    (restartedInfinityTwoMap_readout t N)
  change (restartedInfinityReadout t N).hom.hom
      ((nativeInfinityMap (restartedTwoMap t N) t).hom (restartedClass t N 3)) =
    NativeInfinityModSix.scalarTwo.hom
      ((restartedInfinityReadout t N).hom.hom (restartedClass t N 3)) at h
  simpa only [restartedClass_readout, map_zero] using h

end CategoryTheory.SpectralSequence.CoordinateTranslationRestartModSix
