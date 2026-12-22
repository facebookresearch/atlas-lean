/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VeluThreeFlex
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

-- On y²=x³+1 the flex (0,1) gives target y²=x³−27.
example : ((0 : ℚ) * (1 - 8 / (-1)^3))^2 = (-1 + 4 / (-1)^2)^3 - 27 := by
  have h := WeierstrassCurve.velu_three_affine_image (K := ℚ) (A := 0) (B := 1)
    (r := 0) (s := 1) (m := 0) (x := -1) (y := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
