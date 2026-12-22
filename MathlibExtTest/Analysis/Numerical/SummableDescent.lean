/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.SummableDescent
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

private def pulse (n : ℕ) : ℝ := if n = 0 then 1 else 0
private def energyPulse (n : ℕ) : ℝ := if n = 1 then 1 else 0

private theorem pulse_nonneg (n : ℕ) : 0 ≤ pulse n := by
  by_cases h : n = 0 <;> simp [pulse, h]

private theorem energyPulse_nonneg (n : ℕ) : 0 ≤ energyPulse n := by
  by_cases h : n = 1 <;> simp [energyPulse, h]

private theorem pulse_summable : Summable pulse := by
  apply summable_of_sum_range_le pulse_nonneg (c := 1)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [pulse]
    | succ n =>
      rw [Finset.sum_range_succ]
      simpa only [pulse, Nat.succ_ne_zero, ite_false, add_zero] using ih

-- The error increases energy at step zero; the next step dissipates that energy.
private theorem pulse_step (n : ℕ) :
    energyPulse (n + 1) + energyPulse n ≤ energyPulse n + pulse n := by
  cases n with
  | zero => norm_num [energyPulse, pulse]
  | succ n => cases n <;> norm_num [energyPulse, pulse]

example : energyPulse 0 < energyPulse 1 := by norm_num [energyPulse]

example : Summable energyPulse ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto energyPulse atTop (𝓝 l) ∧
    l + (∑' k, energyPulse k) ≤ energyPulse 0 + (∑' k, pulse k) :=
  exists_limit_and_summable_dissipation_of_additive_step energyPulse energyPulse pulse
    energyPulse_nonneg energyPulse_nonneg pulse_nonneg pulse_summable pulse_step
