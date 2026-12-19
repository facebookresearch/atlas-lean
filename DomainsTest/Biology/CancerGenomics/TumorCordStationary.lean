/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorCordStationary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the stationary tumor cord
-/

open Real Domains.Biology.CancerGenomics.TumorCordStationary

-- At `k = log 2`, `cosh k = (2 + 1/2)/2 = 5/4`, so the nutrient at the interface is
-- `cosh 0/cosh k = 4/5`; a linear or exponential profile would give a different value.
private theorem cosh_log_two : cosh (log 2) = 5 / 4 := by
  rw [cosh_eq, exp_log (by norm_num), exp_neg, exp_log (by norm_num)]
  norm_num

example : nutrient (log 2) 1 = 4 / 5 := by
  unfold nutrient
  rw [sub_self, mul_zero, cosh_zero, cosh_log_two]
  norm_num

-- The nutrient is `1` at the vessel wall.
example : nutrient (log 2) 0 = 1 := nutrient_zero _

-- It strictly decreases across the cord.
example : nutrient 1 1 < nutrient 1 (1 / 2) :=
  nutrient_strictAntiOn one_pos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

-- It stays in `(0, 1]`.
example : 0 < nutrient 3 (1 / 2) ∧ nutrient 3 (1 / 2) ≤ 1 :=
  nutrient_pos_le_one 3 ⟨by norm_num, by norm_num⟩

-- Depletion at the interface: `1 − 4/5 = 1/5 ≤ (log 2)²`.
example : 1 - nutrient (log 2) 1 ≤ (log 2) ^ 2 := one_sub_nutrient_le _ _

-- The stress at `F₀ = 0`, `w = 1`, `h = 2`, `x = 1/2` is `2 (1 − 1/4)/2 = 3/4`; a linear profile
-- `1 − x` would give `1/2`.
example : stress 0 1 2 (1 / 2) = 3 / 4 := by
  unfold stress; norm_num

-- The stress meets the stress-free value at the interface.
example : stress 7 1 2 1 = 7 := (stress_ode 7 1 2 1).2.2.2

-- Closeness: `|stress − F₀| ≤ w² |h|/2 = 1`.
example : |stress 0 1 2 (1 / 2) - 0| ≤ 1 ^ 2 * |(2 : ℝ)| / 2 :=
  abs_stress_sub_le 0 1 2 ⟨by norm_num, by norm_num⟩

-- A non-unit width and a signed source: at `F₀ = 3/4`, `w = 2`, `h = −1/3`, `x = 1/2` the stress is
-- `3/4 + 4 · (−1/3) · (3/4)/2 = 1/4`; replacing `w²` by `w` would give `1/2`.
example : stress (3 / 4) 2 (-1 / 3) (1 / 2) = 1 / 4 := by
  unfold stress; norm_num

-- An interior nutrient value: at `k = log 4`, `x = 1/2`, `cosh(log 2)/cosh(log 4) = (5/4)/(17/8)
-- = 10/17`.
private theorem cosh_log_four : cosh (log 4) = 17 / 8 := by
  rw [cosh_eq, exp_log (by norm_num), exp_neg, exp_log (by norm_num)]
  norm_num

example : nutrient (log 4) (1 / 2) = 10 / 17 := by
  unfold nutrient
  have h : log 4 * (1 - 1 / 2) = log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [h, cosh_log_two, cosh_log_four]
  norm_num
