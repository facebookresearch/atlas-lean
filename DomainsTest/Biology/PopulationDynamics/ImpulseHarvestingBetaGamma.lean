/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ImpulseHarvestingBetaGamma
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! # Boundary tests for a cubic continuation surplus -/

@[expose] public section

open ImpulseHarvesting

private noncomputable def cubic (x : ℝ) : ℝ := x * (x - 3) ^ 2

private theorem deriv_cubic (x : ℝ) : deriv cubic x = (x - 3) ^ 2 + x * (2 * (x - 3)) := by
  rw [show cubic = id * (fun t : ℝ ↦ t - 3) ^ 2 by funext t; rfl]
  simpa [mul_assoc] using
    ((hasDerivAt_id x).mul (((hasDerivAt_id x).sub_const 3).pow 2)).deriv

private theorem cubic_band : IsFittedBand cubic id 4 1 3 := by
  norm_num [IsFittedBand, surplus, ImpulseHarvesting.slope, deriv_cubic, cubic]

-- Reversing the cost sign must not produce the same band.
example : ¬ IsFittedBand cubic id (-4) 1 3 := by
  norm_num [IsFittedBand, surplus, ImpulseHarvesting.slope, deriv_cubic, cubic]

-- At the trigger and above it, the initial reset is charged exactly once.
example : candidate (fun x ↦ 2 * x) cubic id 3 3 = 6 ∧
    candidate (fun x ↦ 2 * x) cubic id 3 5 = 10 ∧
    candidate (fun x ↦ 2 * x) cubic id 3 2 = 6 := by
  norm_num [candidate, surplus, ImpulseHarvesting.slope, deriv_cubic, cubic]

example : candidate (fun x ↦ 2 * x) cubic id 3 5 =
    candidate (fun x ↦ 2 * x) cubic id 3 1 + (10 - 2) - 4 := by
  convert candidate_reset (K := fun x ↦ 2 * x) cubic_band (x := 5) (by norm_num) using 1
  norm_num

-- The continuation derivative tends to the marginal revenue from the left of the trigger.
example : Filter.Tendsto (deriv (candidate (fun x ↦ 2 * x) cubic id 3))
    (nhdsWithin (3 : ℝ) (Set.Iio 3)) (nhds 2) := by
  apply tendsto_deriv_candidate_left
  · fun_prop
  · simpa using (hasDerivAt_id (3 : ℝ)).const_mul 2
  · unfold cubic
    fun_prop
  · fun_prop
  · simp

-- A stock introduced above the trigger has a separate pre-initial value at time zero.
example (X : NNReal → Unit → ℝ) : preValue 5 X 0 () = 5 ∧ preValue 0 X 0 () = 0 := by
  simp [preValue]
