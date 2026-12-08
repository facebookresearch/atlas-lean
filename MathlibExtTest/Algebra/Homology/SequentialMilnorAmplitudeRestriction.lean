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
# Restriction of scalars preserves a nonzero Milnor obstruction

Restrict the finite-support shift tower from F₂-modules to ℤ-modules.
The restriction functor is exact, faithful, and preserves products.
Its top R¹lim coefficient comparison carries the nonzero source class
to a nonzero class in the restricted tower.

The coefficient Milnor middle map sends the source H¹(holim K) class
to the class obtained from the target top isomorphism.
The upper bound one and failure of upper bound zero persist,
and faithful restriction detects the sharp-bound condition.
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

/-- The coefficient Milnor middle map sends the source homotopy-limit class to holimClass. -/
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

/-- Faithful restriction preserves and reflects the sharp degree-zero upper bound. -/
theorem faithful_sharp_detection : SequentialMilnorAmplitude.HolimLE mapped 0 ↔
    SequentialMilnorAmplitude.HolimLE K 0 :=
  SequentialMilnorAmplitudeDetection.sharp_bound_iff Φ SequentialMilnorAmplitudeFinsupp.stage_bound

end SequentialMilnorAmplitudeRestriction
