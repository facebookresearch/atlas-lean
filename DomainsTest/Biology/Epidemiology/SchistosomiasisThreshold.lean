/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SchistosomiasisThreshold
import Mathlib.Tactic.NormNum

/-!
# Boundary cases for the schistosomiasis threshold
-/

namespace DomainsTest.Biology.Epidemiology.SchistosomiasisThreshold

open Domains.Biology.Epidemiology.SchistosomiasisCycle

-- Unit parameters and the empty initial state give a boundary case of the global claim.
private def unitRates : Params := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

-- Both the strict threshold and boundary hypotheses are inhabited.
private theorem unit_boundary :
    unitRates.Positive ∧ RB unitRates < 1 ∧ (0 : State) ∈ feasibleRegion unitRates := by
  refine ⟨by norm_num [Params.Positive, unitRates], ?_, ?_⟩
  · rw [RB, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num [RH, RS, unitRates]
  · refine ⟨fun _ => le_rfl, ?_, ?_, ?_, ?_⟩ <;> norm_num [unitRates]

open WantedExt.Biology.SchistosomiasisThresholdWanted Filter Topology

-- The all-zero boundary state starts a trapped forward solution, and that solution converges.
example : ∃ x, ForwardSolution unitRates x ∧ x 0 = 0 ∧
    (∀ t, 0 ≤ t → x t ∈ feasibleRegion unitRates) ∧
    Tendsto x atTop (𝓝 (diseaseFree unitRates)) := by
  obtain ⟨hp, hR, h₀⟩ := unit_boundary
  obtain ⟨_, hex, hlim⟩ := (diseaseFree_threshold unitRates hp).2.2.2.1 hR
  obtain ⟨x, hx, hx₀, hreg⟩ := hex 0 h₀
  exact ⟨x, hx, hx₀, hreg, hlim x hx (hx₀ ▸ h₀)⟩

-- The normalized derivative is exactly −1/6, independently of the square root in the threshold.
example : unitRates.ω / RB unitRates * deriv (fun ω : ℝ => RB {unitRates with ω := ω}) unitRates.ω =
    -(1 / 6) := by
  rw [(diseaseFree_threshold unitRates unit_boundary.1).2.2.2.2.2.1]
  norm_num [unitRates]

-- The strict upper branch is inhabited as well: here the squared threshold is 7/6.
private def upperRates : Params := {unitRates with ΛS := 7}

example : ¬ LyapunovStable upperRates nonnegative (diseaseFree upperRates) := by
  have hp : upperRates.Positive := by norm_num [Params.Positive, upperRates, unitRates]
  apply (diseaseFree_threshold upperRates hp).2.2.1
  rw [RB, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [RH, RS, upperRates, unitRates]

end DomainsTest.Biology.Epidemiology.SchistosomiasisThreshold
