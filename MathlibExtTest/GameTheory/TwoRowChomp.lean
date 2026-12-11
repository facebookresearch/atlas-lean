/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoRowChomp
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoRowChomp

example : Move 5 4 2 2 ∧ Move 2 2 2 1 := by norm_num [Move]
example : ¬ Move 1 0 1 0 := by simp [Move]
example : Move 5 4 5 1 ∧ Move 5 1 2 1 := by norm_num [Move]
