/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.SpikeInitiationThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the slow-input spike threshold -/

open Domains.Biology.Neuroscience.SpikeInitiationThreshold

namespace SpikeInitiationThresholdTest

private noncomputable def cell : Parameters Unit where
  gL := 2
  eL := -2
  gNa := 2
  eNa := -2
  vA := -4
  kA := 2
  h := 1 / 2
  g := fun _ => 2
  e := fun _ => 6
  gL_pos := by norm_num
  gNa_pos := by norm_num
  vA_lt_eNa := by norm_num
  kA_pos := by norm_num
  h_mem := by constructor <;> norm_num
  g_nonneg := by intro i; norm_num

-- Equal leak and auxiliary conductances put the effective reversal halfway between −2 and 6.
example : gTot cell = 4 ∧ effectiveReversal cell = 2 := by
  norm_num [gTot, effectiveReversal, cell]

-- Doubling the total conductance and halving availability each adds 2 log 2 to the baseline.
example : spikeThreshold cell = -4 + 4 * Real.log 2 := by
  norm_num [spikeThreshold, baselineThreshold, gTot, cell, Real.log_div] <;> ring

-- At the activation midpoint the passive currents, sodium term and applied current sum to 29.
example : eifMembraneRHS cell (-4) 3 = 29 := by
  rw [← (thresholdEquationForSpikeInitiation cell).1]
  norm_num [approxMembraneRHS, cell]

example : deriv (eifCurrentVoltage cell) (spikeThreshold cell) = 0 ∧
    ∀ V, V ≠ spikeThreshold cell → eifCurrentVoltage cell (spikeThreshold cell) <
      eifCurrentVoltage cell V := by
  obtain ⟨_, _, hcrit, _, _, hmin, _, _⟩ := thresholdEquationForSpikeInitiation cell
  exact ⟨(hcrit _).mpr rfl, hmin⟩

-- A zero-conductance channel remains in the family, but its reversal cannot affect the threshold.
private noncomputable def resting : Parameters Unit :=
  { cell with h := 1, h_mem := by constructor <;> norm_num,
              g := fun _ => 0, g_nonneg := fun _ => le_rfl }

example : spikeThreshold resting = baselineThreshold resting ∧ baselineThreshold resting = -4 := by
  obtain ⟨_, _, _, _, _, _, _, hbase⟩ := thresholdEquationForSpikeInitiation resting
  exact ⟨hbase rfl (fun _ => rfl), by norm_num [baselineThreshold, resting, cell]⟩

end SpikeInitiationThresholdTest
