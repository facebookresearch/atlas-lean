/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.TetrationIterateGamma
import Mathlib.Analysis.Complex.ExponentialBounds

open MetaMathlibExt Real Filter Topology

-- At bases 2 and 4, the first two tower heights and logarithms give 1 and 2.
example :
    (logb 2)^[0] ((fun x : ℝ => 4 ^ x)^[0] 1) = 1 ∧
      (logb 2)^[1] ((fun x : ℝ => 4 ^ x)^[1] 1) = 2 := by
  constructor
  · simp
  · simp only [Function.iterate_one, rpow_one]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num [rpow_two],
      logb_rpow (by norm_num) (by norm_num)]

-- The public theorem supplies both conclusions for the concrete bases 3 and 9.
example :
    StrictMono (fun n : ℕ => (logb 3)^[n] ((fun x : ℝ => 9 ^ x)^[n] 1)) ∧
      ∃ L : ℝ, Tendsto (fun n : ℕ => (logb 3)^[n] ((fun x : ℝ => 9 ^ x)^[n] 1))
        atTop (𝓝 L) := by
  apply iterate_logb_tetration_strictMono_and_converges
  · have h : 1 / exp 1 < (1 : ℝ) := (div_lt_one (exp_pos _)).mpr
      (one_lt_exp_iff.mpr zero_lt_one)
    exact (exp_lt_exp.mpr h).trans (by linarith [exp_one_lt_d9])
  · norm_num
