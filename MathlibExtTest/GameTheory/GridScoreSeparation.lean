/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GridScoreSeparation
import Mathlib.Tactic

open MathlibExt.GameTheory.GridScoreSeparation

example : ((2 / 5 : ℝ) - 3 / 5) ^ 2=1 / 25 := by norm_num
