/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.PadeBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the Padé bound for the logarithm

* `log 2 ≥ 2/3` and `log (1/2) ≤ -2/3`.
* At `x = 1` both bounds are equalities `0 = log 1`.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.Log.PadeBounds

open Real

example : (2 : ℝ) / 3 ≤ log 2 := by
  have h := two_mul_sub_one_div_add_one_le_log (x := 2) (by norm_num)
  norm_num at h
  exact h

example : log (1 / 2 : ℝ) ≤ -(2 / 3) := by
  have h := log_le_two_mul_sub_one_div_add_one (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

example : 2 * ((1 : ℝ) - 1) / (1 + 1) ≤ log 1 :=
  two_mul_sub_one_div_add_one_le_log le_rfl

example : log (1 : ℝ) ≤ 2 * (1 - 1) / (1 + 1) :=
  log_le_two_mul_sub_one_div_add_one one_pos le_rfl

end MathlibExtTest.Analysis.SpecialFunctions.Log.PadeBounds
