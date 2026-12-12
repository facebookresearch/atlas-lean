/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatrixProbabilityFloors
import Mathlib.Tactic

open MathlibExt.GameTheory.MatrixProbabilityFloors

example : (1 - (1 / 4 : ℝ)) * 3 + 1 / 4 * 1 = 5 / 2 := by norm_num
