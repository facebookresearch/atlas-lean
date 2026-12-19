/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SixthMomentBitCutoff
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : ¬ ∀ a b : ℝ,
    ((a+b/2)^6+(a-b/2)^6)/2 ≤ (((a+b)^2+(a-b)^2)/2)^3 := by
  intro h
  have bad := (sixth_moment_bit_cutoff (1/2) (by norm_num)).mp (by simpa [div_eq_mul_inv, mul_comm] using h)
  have t := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5))).mp bad
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg (5:ℝ)]
