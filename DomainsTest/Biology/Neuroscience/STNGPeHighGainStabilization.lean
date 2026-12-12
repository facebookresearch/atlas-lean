/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.STNGPeHighGainStabilization
import Mathlib.Tactic.NormNum

/-! # Checks of the STN–GPe saturation example -/

open Domains.Biology.Neuroscience.STNGPe
open scoped NNReal

-- A unit STN→GPe kernel sees the STN ramp at time 2−1, not at time 2 or with the GPe lag.
example : fieldRhs (fun i j _ _ => if i = 1 ∧ j = 0 then 1 else 0)
    (fun j _ _ => if j = 0 then 1 else 0) 5 (fun j _ t => if j = 0 then t else 0)
    1 0 2 = sigmoid 1 := by
  norm_num [fieldRhs, Fin.sum_univ_two, intervalIntegral.integral_const]

-- For zero coupling, the constant target is an equilibrium at *every* feedback gain.
example (k : ℝ) : IsFieldSolution 0 0 k (fun _ _ _ => 1 / 2) := by
  intro i r _ t
  simpa [fieldRhs, sigmoid] using (hasDerivAt_const t (1 / 2 : ℝ))

-- A nonzero delay actually contributes to the functional: one population at unit deviation,
-- delay 2, and unit weight gives instantaneous energy 1/2 and memory energy 2.
example : energy (fun _ _ _ => 2) 1 (fun i _ _ => if i = 0 then 1 else 0) 0 = 5 / 2 := by
  norm_num [energy, Fin.sum_univ_two, intervalIntegral.integral_const]

-- The witness has genuine finite spatial energy in both populations at *every* time.
example (k : ℝ≥0) : ∃ z, IsFieldSolution 0 0 k z ∧
    ∀ i t, IntervalIntegrable (fun r => (z i r t - 1 / 2) ^ 2) MeasureTheory.volume 0 1 := by
  obtain ⟨z, hz, hspace, _⟩ := exists_saturation_witness k
  refine ⟨z, hz, fun i t => ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_⟩
  have hc : ContinuousOn (fun r => z i r t) (Set.Icc 0 1) :=
    continuousOn_const.congr (hspace i t)
  exact (hc.sub continuousOn_const).pow 2

-- At zero gain the forced upper bound is already 2, not merely below 4.
example {γ : ℝ} (h : UnitWeightEstimate 0 γ) : γ ≤ 2 := by
  simpa using (damping_le_of_unitWeightEstimate 0 h).1

-- Equality at the gain-independent ceiling is impossible at any gain.
example (k : ℝ≥0) : ¬ UnitWeightEstimate k 4 := by
  intro h
  obtain ⟨hle, hlt⟩ := damping_le_of_unitWeightEstimate k h
  exact (lt_irrefl _) (hle.trans_lt hlt)
