/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeCofinal
public import MathlibExtTest.Algebra.Homology.SequentialMilnorAmplitudeFinsupp
public import MathlibExtTest.Algebra.Homology.SequentialMilnorAmplitudeUnboundedLower
public import MathlibExtTest.Algebra.Homology.SequentialRlimAmplitudeUnboundedLower

/-!
# Non-ML and unbounded-lower clients after finite-tail restriction

The nonzero H¹ class of the finite-support shift tower remains nonzero
under the finite-tail homotopy-limit map, so every tail still fails the
sharp upper bound zero. The constant zero-differential family remains
sharp above zero and retains nonzero cohomology in every nonpositive
degree after restriction. Its derived-limit upper bound is also preserved.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialMilnorAmplitudeFiniteTailTests

private abbrev negativeTower := SequentialMilnorAmplitudeFinsupp.K
private abbrev positiveTower := SequentialMilnorAmplitudeUnboundedLower.K

local instance : HasDerivedCategory (ModuleCat (ZMod 2)) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat (ZMod 2)) := HasDerivedCategory.standard

def tailClass (offset : ℕ) :
    (sequentialHomotopyLimit (SequentialTailDifference.tail offset negativeTower)).homology 1 :=
  (homologyMap (SequentialTailNativeHolim.map offset negativeTower) 1).hom
    SequentialMilnorAmplitudeFinsupp.holimClass

theorem tailClass_ne_zero (offset : ℕ) : tailClass offset ≠ 0 := by
  haveI : QuasiIso (SequentialTailNativeHolim.map offset negativeTower) :=
    SequentialTailDerivedAgreement.map_quasiIso_tower offset negativeTower
  have hi := (ModuleCat.mono_iff_injective
    (homologyMap (SequentialTailNativeHolim.map offset negativeTower) 1)).mp inferInstance
  intro h
  apply SequentialMilnorAmplitudeFinsupp.holimClass_ne_zero
  apply hi
  simpa only [tailClass, map_zero] using h

theorem negative_tail_stage_bound (offset : ℕ) :
    SequentialMilnorAmplitude.StageLE (SequentialTailDifference.tail offset negativeTower) 0 :=
  SequentialMilnorAmplitudeCofinal.stage_le_reindex (SequentialCofinalIndex.tail offset)
    negativeTower 0 SequentialMilnorAmplitudeFinsupp.stage_bound

theorem negative_tail_holim_one_not_isZero (offset : ℕ) :
    ¬ IsZero ((sequentialHomotopyLimit
      (SequentialTailDifference.tail offset negativeTower)).homology 1) := by
  intro h
  have hid := h.eq_of_src (𝟙 _) 0
  exact tailClass_ne_zero offset (congrArg (fun f => f.hom (tailClass offset)) hid)

theorem negative_tail_not_sharp (offset : ℕ) :
    ¬ SequentialMilnorAmplitude.HolimLE (SequentialTailDifference.tail offset negativeTower) 0 := by
  intro h
  exact SequentialMilnorAmplitudeFinsupp.holim_not_sharp
    ((SequentialMilnorAmplitudeCofinal.holim_le_tail_iff offset negativeTower 0).mpr h)

theorem positive_tail_sharp (offset : ℕ) :
    SequentialMilnorAmplitude.HolimLE (SequentialTailDifference.tail offset positiveTower) 0 :=
  (SequentialMilnorAmplitudeCofinal.holim_le_tail_iff offset positiveTower 0).mp
    SequentialMilnorAmplitudeUnboundedLower.sharp_native_holim

theorem positive_tail_negative_not_isZero (offset : ℕ) (q : ℤ) (hq : q ≤ 0) :
    ¬ IsZero ((sequentialHomotopyLimit
      (SequentialTailDifference.tail offset positiveTower)).homology q) := by
  intro h
  exact SequentialMilnorAmplitudeUnboundedLower.native_negative_homology_not_isZero q hq
    ((SequentialMilnorAmplitudeCofinal.tail_homology_zero_iff offset positiveTower q).mpr h)

theorem positive_reindexed_Rlim_sharp (offset : ℕ) :
    SequentialRlimAmplitude.LE
      ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail offset)).obj
        SequentialRlimAmplitudeUnboundedLower.I) 0 :=
  (SequentialMilnorAmplitudeCofinal.rlim_le_cofinal_iff (SequentialCofinalIndex.tail offset)
    SequentialRlimAmplitudeUnboundedLower.I 0).mp
      SequentialRlimAmplitudeUnboundedLower.sharp_native_Rlim

end SequentialMilnorAmplitudeFiniteTailTests
