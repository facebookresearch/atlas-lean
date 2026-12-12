/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParallelTollStability
import Mathlib.Tactic

open MathlibExt.GameTheory.ParallelTollStability

example : (1 / 2 : ℝ) - (1 - 1 / 3) / 2 = 1 / 6 := by norm_num
example : ((1 / 6 : ℝ) ^ 2 + (-1 / 6 : ℝ) ^ 2) = (1 / 3 : ℝ) ^ 2 / 2 := by norm_num
