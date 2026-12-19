/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.InsertionMarginRepair
import Mathlib.Tactic

open MathlibExt.GameTheory.InsertionMarginRepair

example : score (fun i => if i=1 then (-3 : ℝ) else 2) 3=1 := by
  norm_num [score, Finset.sum_range_succ]
