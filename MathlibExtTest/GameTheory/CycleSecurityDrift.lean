/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CycleSecurityDrift
import Mathlib.Tactic

open MathlibExt.GameTheory.CycleSecurityDrift

-- The cycle with three vertices can put masses 1/6, 1/3 and 1/2 in that order.
example : Safe 2 (1 / 6) (fun i => ((i : ℝ) + 1) / 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _; positivity
  · norm_num [Finset.sum_range_succ]
  · norm_num
  · intro i _; push_cast; linarith
