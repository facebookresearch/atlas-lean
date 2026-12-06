/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondBlichfeldtBound

open Real

-- The bound at `t = 4`, the first codimension it covers: `5^(1/4) ≤ π/2`.
example : (5 : ℝ) ^ (1 / (4 : ℝ)) ≤ π / 2 := by
  have := GaudronRemond.one_add_rpow_one_div_le_pi_div_two 4 le_rfl
  norm_num at this ⊢
  exact this

-- The bound at `t = 10`.
example : (11 : ℝ) ^ (1 / (10 : ℝ)) ≤ π / 2 := by
  have := GaudronRemond.one_add_rpow_one_div_le_pi_div_two 10 (by norm_num)
  norm_num at this ⊢
  exact this
