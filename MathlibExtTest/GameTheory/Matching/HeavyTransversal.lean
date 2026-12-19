/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HeavyTransversal
import Mathlib.Tactic

open MathlibExt.GameTheory.HeavyTransversal

example : (4 : ℝ) / (5 + 1) ^ 2 = 1 / 9 := by norm_num
