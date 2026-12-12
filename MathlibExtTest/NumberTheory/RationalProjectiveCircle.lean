/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalProjectiveCircle
import Mathlib.Tactic.NormNum

open Projectivization

-- The tangent parameter maps to the base point, not to a missing affine value.
example : (rationalCircleEquiv (mk ℚ ![0, 1] (by simp))).1 = mk ℚ ![-1, 0, 1] (by simp) := by
  convert rationalCircleEquiv_mk ![0, 1] (by simp) (by norm_num) using 1
  norm_num
