/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SwitchFeeHindsight
import Mathlib.Tactic

open MathlibExt.GameTheory.SwitchFeeHindsight

example : let l := fun b : Bool => if b then (3 : ℝ) else 0
    let m := fun b : Bool => if b then (0 : ℝ) else 3
    cost 1 [l, m, l] false=2 ∧ cost 4 [l, m, l] false=3 := by norm_num [cost]
