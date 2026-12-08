/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.GouyChapmanBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
open MathlibExt.Biology.Biophysics.GouyChapmanWanted

private theorem tanh_log_three_half : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  have h : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
    rw [pow_two, ← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring]
    exact Real.exp_log (by norm_num)
  have he := Real.exp_ne_zero (Real.log 3 / 2)
  have hp := Real.exp_pos (Real.log 3 / 2)
  rw [Real.tanh_eq, Real.exp_neg]
  apply (div_eq_iff (by positivity)).2
  field_simp [he]
  linear_combination h

-- The nonzero potential `2 log 3` gives `g = 1/2` and is recovered by the logarithmic map.
example :
    Real.tanh (2 * Real.log 3 / 4) ∈ Ioo (-1) 1 ∧
    2 * Real.log ((1 + Real.tanh (2 * Real.log 3 / 4)) /
      (1 - Real.tanh (2 * Real.log 3 / 4))) = 2 * Real.log 3 := by
  rw [show 2 * Real.log 3 / 4 = Real.log 3 / 2 by ring, tanh_log_three_half]
  norm_num [mem_Ioo]

example : Real.tanh (2 * Real.log ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) / 4) = 1 / 2 := by
  norm_num1
  rw [show 2 * Real.log 3 / 4 = Real.log 3 / 2 by ring]
  exact tanh_log_three_half

private theorem sqrt_negative_charge : Real.sqrt (4 + (-(8 / 3) : ℝ) ^ 2) = 10 / 3 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

-- From negative charge `-8/3` the square-root inverse selects `g = -1/2` in the interval.
example :
    (-(8 / 3) : ℝ) / (2 + Real.sqrt (4 + (-(8 / 3) : ℝ) ^ 2)) = -(1 / 2) ∧
    (-(1 / 2) : ℝ) ∈ Ioo (-1) 1 ∧ 4 * (-(1 / 2) : ℝ) / (1 - (-(1 / 2) : ℝ) ^ 2) = -(8 / 3) := by
  rw [sqrt_negative_charge]
  norm_num [mem_Ioo]

example :
    let h : ℝ := 4 * (-(1 / 2) : ℝ) / (1 - (-(1 / 2) : ℝ) ^ 2)
    h / (2 + Real.sqrt (4 + h ^ 2)) = -(1 / 2) := by
  dsimp
  rw [show 4 * (-(1 / 2) : ℝ) / (1 - (-(1 / 2) : ℝ) ^ 2) = -(8 / 3) by norm_num,
    sqrt_negative_charge]
  norm_num

-- Both expressions for the charge at the nonzero surface potential evaluate to `8/3`.
example :
    4 * Real.tanh (2 * Real.log 3 / 4) / (1 - Real.tanh (2 * Real.log 3 / 4) ^ 2) = 8 / 3 ∧
    2 * Real.sinh (2 * Real.log 3 / 2) = 8 / 3 := by
  rw [show 2 * Real.log 3 / 4 = Real.log 3 / 2 by ring, tanh_log_three_half,
    show 2 * Real.log 3 / 2 = Real.log 3 by ring, Real.sinh_eq, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

-- Client check through the public bridge, using the zero-potential case.
example : 2 * Real.log ((1 + Real.tanh (0 / 4)) / (1 - Real.tanh (0 / 4))) = 0 :=
  (potential_g_charge_bridge.1 0).2
