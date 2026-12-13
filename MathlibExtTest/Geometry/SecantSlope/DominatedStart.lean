/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SecantSlope.DominatedStart
import Mathlib.Tactic.NormNum

/-! Exercise the middle-point bound with negative and with equal slopes. -/

namespace SecantSlope.Tests

example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {u v w : K}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : (0+w)/(v+w) ≤ max ((u+0+w)/(u+v+w)) (w/w) :=
  SecantSlope.middle_le_max hu hv hw (by simp [mul_nonneg hu.le hv.le])
example : ((-3:ℚ)+(-2))/(1+1) ≤ max ((-1-3-2)/(1+1+1)) (-2/1) := by norm_num

end SecantSlope.Tests
