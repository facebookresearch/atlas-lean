/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernsteinFactor
import Mathlib.Tactic

open MathlibExt.Probability.Statistics

-- The zero-scale branch is the Gaussian cumulant; the nonzero branch uses the total real log.
example : empiricalBernsteinPsi 0 3 = 9 / 2 := by norm_num [empiricalBernsteinPsi]
example : empiricalBernsteinPsi 2 (1 / 2) = -(1 / 4) := by norm_num [empiricalBernsteinPsi]

-- At c = 2, tilt 1/4, the nonzero residual -1 is strictly inside its allowed range.
example : Real.exp (-(1 / 4) - empiricalBernsteinPsi 2 (1 / 4)) ≤ 3 / 4 := by
  convert empiricalBernstein_factor_le (c := 2) (l := 1 / 4) (x := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num
