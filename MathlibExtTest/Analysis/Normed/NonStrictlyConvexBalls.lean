/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.NonStrictlyConvexBalls
import Mathlib.Analysis.Convex.StrictConvexSpace

open MeasureTheory Set

-- In Mathlib's terms, `C([0,1])` is not a strictly convex space.
example : ¬ StrictConvexSpace ℝ C(Icc (0 : ℝ) 1, ℝ) := fun _ ↦
  NonStrictlyConvexBalls.not_strictlyConvex_unitBall_continuousMap fun x y hx hy hne t ht ↦
    norm_combo_lt_of_ne hx.le hy.le hne ht.1 (by linarith [ht.2]) (by ring)

-- The same conclusion for `L¹` on the unit interval.
example : ¬ StrictConvexSpace ℝ (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) := fun _ ↦
  NonStrictlyConvexBalls.not_strictlyConvex_unitBall_L1 fun x y hx hy hne t ht ↦
    norm_combo_lt_of_ne hx.le hy.le hne ht.1 (by linarith [ht.2]) (by ring)

-- And for `L^∞` on the unit interval.
example : ¬ StrictConvexSpace ℝ (Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) := fun _ ↦
  NonStrictlyConvexBalls.not_strictlyConvex_unitBall_Linfty fun x y hx hy hne t ht ↦
    norm_combo_lt_of_ne hx.le hy.le hne ht.1 (by linarith [ht.2]) (by ring)
