/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.MixedDifference
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set SignType

-- The interaction vanishes along a flat (affine) rescaling, even for two positive steps.
example (x a b : ℝ) : (x + a + b) - (x + a) - (x + b) + x = 0 := by ring

-- Oppositely oriented steps of unequal size give a strictly negative difference.
example (x : ℝ) : Real.exp (x + 2 - 3) - Real.exp (x + 2) - Real.exp (x - 3) + Real.exp x < 0 := by
  apply sign_eq_neg_one_iff.mp
  simpa only [sub_eq_add_neg] using (show
    sign (Real.exp (x + 2 + -3) - Real.exp (x + 2) - Real.exp (x + -3) + Real.exp x) = -1 by
    rw [strictConvexOn_exp.sign_mixedDifference, sign_pos (by norm_num : (0 : ℝ) < 2),
      sign_neg (by norm_num : (-3 : ℝ) < 0), one_mul])
