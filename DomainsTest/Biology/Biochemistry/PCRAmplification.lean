/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.PCRAmplification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for idealized exponential PCR amplification
-/

open Domains.Biology.Biochemistry.PCRAmplification

/-- Non-vacuity: `N c = 3 · 2 ^ c` follows the recurrence with `N₀ = 3` and exact doubling
`E = 2`, and the theorem gives a unique real cycle `c ≥ 0` at which the threshold `24` is
reached. -/
example : ∃! c : ℝ, 0 ≤ c ∧ 3 * (2 : ℝ) ^ c = 24 := by
  have h := idealized_pcr_amplification (N₀ := 3) (E := 2) (N := fun c ↦ (3 : ℝ) * 2 ^ c)
    (by norm_num) (by norm_num) (by simp) (fun c ↦ by ring)
  exact (h.2.1 24 (by norm_num) (by norm_num)).1

/-- Threshold cycle: from `N₀ = 1` with `E = 2`, the threshold `N_t = 8` is reached at cycle
`3 = log 8 / log 2`, and `N₀ = 8 · 2 ^ (-3)`. -/
example : (3 : ℝ) = Real.log (8 / 1) / Real.log 2 ∧ (1 : ℝ) = 8 * 2 ^ (-3 : ℝ) := by
  have h := idealized_pcr_amplification (N₀ := 1) (E := 2) (N := fun c ↦ (2 : ℝ) ^ c)
    (by norm_num) (by norm_num) (by simp) (fun c ↦ by ring)
  exact (h.2.1 8 (by norm_num) (by norm_num)).2 3 (by norm_num) (by norm_num)

/-- One cycle earlier means twice as much template: with `E = 2`, threshold `N_t = 8`, and
threshold cycles `2` and `3`, the starting amounts are in the ratio `2 / 1 = 2 ^ (3 - 2)`. -/
example : (2 : ℝ) / 1 = 2 ^ ((3 : ℝ) - 2) := by
  have h := idealized_pcr_amplification (N₀ := 1) (E := 2) (N := fun c ↦ (2 : ℝ) ^ c)
    (by norm_num) (by norm_num) (by simp) (fun c ↦ by ring)
  exact h.2.2.1.1 2 1 8 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- With different efficiencies `E_A = 3 / 2` and `E_B = 2`, equal threshold cycles `1` at the
threshold `3` still give different starting amounts, `2 / (3 / 2) = 2 ^ 1 / (3 / 2) ^ 1 ≠ 1`. -/
example : (2 : ℝ) / (3 / 2) = 2 ^ (1 : ℝ) / (3 / 2) ^ (1 : ℝ) ∧ (2 : ℝ) / (3 / 2) ≠ 1 := by
  have h := idealized_pcr_amplification (N₀ := 1) (E := 2) (N := fun c ↦ (2 : ℝ) ^ c)
    (by norm_num) (by norm_num) (by simp) (fun c ↦ by ring)
  exact ⟨(h.2.2.1.2 (3 / 2) 2 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).1
    2 (3 / 2) 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by norm_num⟩

/-- Dilution series at `E = 2`: the slope of the threshold cycle against `log₁₀ N₀` is
`-1 / log₁₀ 2`, and `10 ^ (-1 / slope)` recovers `E = 2`. -/
example : ∃ s : ℝ, s = -1 / Real.logb 10 2 ∧ (2 : ℝ) = 10 ^ (-1 / s) := by
  have h := idealized_pcr_amplification (N₀ := 1) (E := 2) (N := fun c ↦ (2 : ℝ) ^ c)
    (by norm_num) (by norm_num) (by simp) (fun c ↦ by ring)
  obtain ⟨-, s, hs, -, hE⟩ := h.2.2.2 8 (by norm_num)
  exact ⟨s, hs, hE⟩
