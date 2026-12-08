/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.SequentialMilnorAmplitudeFinsupp
public import MathlibExtTest.Algebra.Homology.RestrictionUnboundedNoninjectiveData
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeCoefficients
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeDetection

/-!
# Actual coefficient transport of a nonzero Milnor amplitude obstruction

Restrict the original F2 finite-support tower to integer modules through
the actual native restriction functor. Exactness retains its original
stage bound, and native product preservation gives the actual top R1lim
coefficient isomorphism. The original nonzero top class stays nonzero.

The native coefficient Milnor map carries the actual source H1 class to
the independently computed target top class under the earned amplitude
isomorphism. Thus the one-step loss and failure of the sharp zero upper
bound are retained by these literal coefficient maps, without a chosen
output map or injectivity preservation assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialMilnorAmplitudeRestriction

abbrev Φ := RestrictionUnboundedNoninjectiveData.F
abbrev C := RestrictionUnboundedNoninjectiveData.C
abbrev D := RestrictionUnboundedNoninjectiveData.D
abbrev K := SequentialMilnorAmplitudeFinsupp.K
abbrev mapped := SequentialHolimMilnorCoefficients.mapped Φ K

theorem mapped_stage_bound : SequentialMilnorAmplitude.StageLE mapped 0 :=
  SequentialMilnorAmplitudeCoefficients.mapped_stage_bound Φ SequentialMilnorAmplitudeFinsupp.stage_bound

abbrev topCoefficientIso := SequentialMilnorAmplitudeCoefficients.topCoefficientIso
  (F := Φ) (K := K) (a := 0)

def topClass : SequentialMilnorAmplitude.topObstruction mapped 0 :=
  topCoefficientIso.hom.hom (SequentialMilnorAmplitudeFinsupp.topClass :
    Φ.obj (SequentialMilnorAmplitude.topObstruction K 0))

theorem topClass_read : topCoefficientIso.inv.hom topClass =
    (SequentialMilnorAmplitudeFinsupp.topClass : Φ.obj (SequentialMilnorAmplitude.topObstruction K 0)) :=
  ModuleCat.inv_hom_apply _ _

theorem topClass_ne_zero : topClass ≠ 0 := by
  intro h
  exact SequentialMilnorAmplitudeFinsupp.topClass_ne_zero
    (by rw [← topClass_read, h, map_zero])

def holimClass : (sequentialHomotopyLimit mapped).homology 1 :=
  (SequentialMilnorAmplitude.topIso mapped 0 mapped_stage_bound).hom.hom topClass

theorem holimClass_read : (SequentialMilnorAmplitude.topIso mapped 0 mapped_stage_bound).inv.hom
    holimClass = topClass := ModuleCat.inv_hom_apply _ _

theorem holimClass_ne_zero : holimClass ≠ 0 := by
  intro h
  exact topClass_ne_zero (by rw [← holimClass_read, h, map_zero])

/-- This is the actual published coefficient Milnor middle map, with
its original source cohomology class and independently computed target. -/
theorem actual_coefficient_map_value :
    (SequentialHolimMilnorCoefficients.middle Φ K 1).hom
      (SequentialMilnorAmplitudeFinsupp.holimClass : Φ.obj ((sequentialHomotopyLimit K).homology 1)) =
        holimClass := by
  have h := congrArg (fun f => f.hom (SequentialMilnorAmplitudeFinsupp.topClass :
    Φ.obj (SequentialMilnorAmplitude.topObstruction K 0)))
      (SequentialMilnorAmplitudeCoefficients.topIso_coefficient Φ SequentialMilnorAmplitudeFinsupp.stage_bound)
  exact h.symm

theorem actual_coefficient_map_nonzero :
    (SequentialHolimMilnorCoefficients.middle Φ K 1).hom
      (SequentialMilnorAmplitudeFinsupp.holimClass : Φ.obj ((sequentialHomotopyLimit K).homology 1)) ≠ 0 := by
  rw [actual_coefficient_map_value]
  exact holimClass_ne_zero

theorem one_step : SequentialMilnorAmplitude.HolimLE mapped 1 :=
  SequentialMilnorAmplitude.one_step mapped_stage_bound

theorem not_sharp : ¬ SequentialMilnorAmplitude.HolimLE mapped 0 := by
  intro h
  have hz := h 1 (by decide)
  exact holimClass_ne_zero (congrArg (fun f => f.hom holimClass) (hz.eq_of_src (𝟙 _) 0))

/-- Actual faithful restriction detects the same sharp-amplitude
condition through native preservation of the original top product. -/
theorem faithful_sharp_detection : SequentialMilnorAmplitude.HolimLE mapped 0 ↔
    SequentialMilnorAmplitude.HolimLE K 0 :=
  SequentialMilnorAmplitudeDetection.sharp_bound_iff Φ SequentialMilnorAmplitudeFinsupp.stage_bound

end SequentialMilnorAmplitudeRestriction
