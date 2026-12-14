/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Dynamics.OneDimensional.RealTentMap

/-! Boundary and orbit tests for the real tent map, with slope three. -/

open OneDimensional.RealTentMap

example : tent 3 0 = 0 := by norm_num [tent]

example : tent 3 1 = 0 := by norm_num [tent]

example : tent 3 (1 / 2) = 3 / 2 := by norm_num [tent]

example : tent 3 (1 / 4) = 3 / 4 := by norm_num [tent]

example : tent 3 (3 / 4) = 3 / 4 := by norm_num [tent]

example : tent 3 (-1) = -3 := by norm_num [tent]

example : tent 3 2 = -3 := by norm_num [tent]

example : (tent 3)^[2] (1 / 2) = -(3 / 2) := by
  change tent 3 (tent 3 (1 / 2)) = -(3 / 2)
  norm_num [tent]

example : (tent 3)^[2] (2 : ℝ) = -9 := by
  change tent 3 (tent 3 2) = -9
  norm_num [tent]

example : (tent 3)^[3] (-1 : ℝ) = -27 := by
  change tent 3 (tent 3 (tent 3 (-1))) = -27
  norm_num [tent]
