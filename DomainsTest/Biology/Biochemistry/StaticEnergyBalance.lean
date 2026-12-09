/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.StaticEnergyBalance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the 3,500 kcal per pound estimate

These examples use numerical inputs to the model, not measurements.
-/

open Domains.Biology.Biochemistry.StaticEnergyBalance Filter MeasureTheory Set
open scoped NNReal

-- The signed integral has the expected orientation even when the endpoint precedes day zero.
example : weightRule 2 (fun _ ↦ 3500) (-3) = staticWeight 2 3500 (-3) := by
  exact (staticWeight_rule_properties (W0 := 2) (dEB0 := 3500)).2.1 (-3)

example : weightRule 2 (fun _ ↦ 3500) (-3) = -1 := by
  norm_num [weightRule, intervalIntegral.integral_const, smul_eq_mul]

-- A unit step gives the same change before day zero, including a zero balance.
example (w : ℝ) : staticWeight w (-1750) (-1) - staticWeight w (-1750) (-2) = -1 / 2 := by
  convert (staticWeight_rule_properties (W0 := w) (dEB0 := -1750)).2.2.1 (-2) using 1 <;>
    norm_num

example (w t : ℝ) : staticWeight w 0 (t + 1) - staticWeight w 0 t = 0 := by
  simpa using (staticWeight_rule_properties (W0 := w) (dEB0 := 0)).2.2.1 t

example (w : ℝ) : Tendsto (staticWeight w (-3500)) atTop atBot :=
  (staticWeight_rule_properties (W0 := w) (dEB0 := -3500)).2.2.2 (by norm_num)

-- At the initial instant even a completely arbitrary rate profile leaves the estimate unchanged.
example (w : ℝ≥0) (i e : ℝ → ℝ≥0) : IsWeightEstimate w i e 0 w := by
  simp [IsWeightEstimate, weightRule]

-- Equal rates give zero net change. A day with a surplus adds to the initial value.
example (w t : ℝ≥0) (r : ℝ → ℝ≥0) : IsWeightEstimate w r r t w := by
  simp [IsWeightEstimate, weightRule]

example : IsWeightEstimate 2 (fun _ ↦ 4000) (fun _ ↦ 500) 1 3 := by
  norm_num [IsWeightEstimate, weightRule, intervalIntegral.integral_const]

-- The estimate is signed: it does not saturate at zero when the deficit persists.
example : IsWeightEstimate 1 (fun _ ↦ 500) (fun _ ↦ 4000) 2 (-1) := by
  norm_num [IsWeightEstimate, weightRule, intervalIntegral.integral_const]

-- On [0,2] a linearly rising intake and zero expenditure give 2 kcal cumulatively,
-- neither the initial rate times two (zero) nor the terminal rate times two (four).
example : IsWeightEstimate 10 Real.toNNReal (fun _ ↦ 0) 2 (10 + 2 / 3500) := by
  have hc : EqOn (fun s : ℝ ↦ (s.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)) (fun s ↦ s)
      (uIcc 0 (2 : ℝ)) := by
    intro s hs
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    simp [Real.coe_toNNReal _ hs.1]
  constructor
  · exact (intervalIntegrable_congr (hc.mono uIoc_subset_uIcc)).2
      (continuous_id.intervalIntegrable _ _)
  · change (10 : ℝ) + 2 / 3500 = 10 + (∫ s in (0 : ℝ)..2, ((s.toNNReal : ℝ) - 0)) / 3500
    have he := intervalIntegral.integral_congr (μ := volume) hc
    calc
      _ = 10 + (∫ s in (0 : ℝ)..2, s) / 3500 := by rw [integral_id]; norm_num
      _ = _ := congrArg (fun x : ℝ ↦ 10 + x / 3500) he.symm

-- A nonintegrable rate at day zero does not give a spurious zero change.
example (w : ℝ) : ¬ IsWeightEstimate 10 (fun s ↦ s⁻¹.toNNReal) (fun _ ↦ 0) 1 w := by
  intro hw
  have he : EqOn (fun s : ℝ ↦ (s⁻¹.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)) (fun s ↦ s⁻¹)
      (uIoc 0 (1 : ℝ)) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp [Real.coe_toNNReal _ (inv_nonneg.mpr hs.1.le)]
  have hi : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 0 1 := (intervalIntegrable_congr he).1 hw.1
  simp at hi

-- A changing gross intake need not spoil the static specialization: only the difference is fixed.
example (w : ℝ≥0) (r : ℝ → ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ (w : ℝ) - t) atTop atBot := by
  have hb (s : ℝ) : (r s : ℝ) - (↑(r s + 3500) : ℝ) = -3500 := by push_cast; ring
  apply tendsto_atBot_of_negative_balance (initialLb := w) (intake := r)
    (expenditure := fun s ↦ r s + 3500) (by norm_num : (-3500 : ℝ) < 0) (fun s _ ↦ hb s)
  intro t
  apply (isWeightEstimate_iff_of_const_balance (fun s _ ↦ hb s)).2
  ring
