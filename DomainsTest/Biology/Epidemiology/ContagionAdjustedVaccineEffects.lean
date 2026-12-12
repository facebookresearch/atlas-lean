/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects.Identification
import Mathlib.Tactic.NormNum

/-! # Checks of the within-partnership time decomposition and mixture identity -/

open Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects
open scoped ENNReal

private def fixture : Partnership Bool Unit where
  treatment := fun _ => (false, true)
  covariates := fun _ => ((), ())
  outsideTime := fun i _ ω => if i then 4 else if ω then 1 else 2
  residualTime := fun _ _ _ _ => 0
  actualOutside := fun i _ => if i then 4 else 2
  actualResidual := fun _ _ => 10

-- At the exposure time itself, a zero residual does not count as a *prior* infection.
example : ¬ fixture.controlledTime false 2 (false, true) false < 2 := by
  rw [Partnership.controlledTime_lt_iff_before _ _ _ le_rfl]
  exact lt_irrefl _

-- Before exposure a strictly earlier outside infection still counts.
example : fixture.controlledTime false 2 (false, true) true < 2 := by
  rw [Partnership.controlledTime_lt_iff_before _ _ _ le_rfl]
  norm_num [fixture]

-- Delaying the second infection by any residual does not shift the first event.
example : min (fixture.observedTime false false) (fixture.observedTime true false) = 2 := by
  have h : fixture.actualOutside false false ≠ fixture.actualOutside (!false) false := by
    norm_num [fixture]
  calc
    _ = min (fixture.actualOutside false false) (fixture.actualOutside (!false) false) :=
      Partnership.min_observedTime_eq_min_actualOutside _ _ _ h
    _ = 2 := by norm_num [fixture]

-- Assignment enrichment with lower partner-arm risk creates a negative observed contrast.
example : ((1 / 4 : ℝ) * (3 / 4) + (3 / 4) * (1 - 3 / 4)) -
    ((1 / 4 : ℝ) * (1 / 4) + (3 / 4) * (1 - 1 / 4)) = -1 / 4 := by
  rw [attackRate_mixture_difference]
  norm_num
