/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.GaussianSecondMoment
import Mathlib.Tactic.NormNum

/-! # The lower, central and upper thresholds of the second-moment bound -/

@[expose] public section

open ProbabilityTheory

example : 0 < ((1 / 2 : ℝ) - 1 - Real.log (1 / 2)) / 2 :=
  gaussian_square_rate_pos (by norm_num) (by norm_num)

example : ((1 : ℝ) - 1 - Real.log 1) / 2 = 0 := by simp

example : 0 < ((2 : ℝ) - 1 - Real.log 2) / 2 :=
  gaussian_square_rate_pos (by norm_num) (by norm_num)
