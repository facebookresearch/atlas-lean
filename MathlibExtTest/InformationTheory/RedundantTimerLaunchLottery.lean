/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RedundantTimerLaunchLottery
import Mathlib.Tactic

open InformationTheory Set

-- At this price the independent-model regret of never launching is already the best
-- deterministic guarantee, but it exceeds the sharp lottery value.
example (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    (7/384:ℝ)<max (7/48*u) (1/48+7/48*u-u^3/6) := by
  have opt := (redundant_timer_launch_lottery (1/2) (by constructor <;> norm_num)).1.2
  have h := opt (show _ from ⟨u,hu,rfl⟩); norm_num at h
  exact lt_of_lt_of_le (by norm_num : (7/384:ℝ)<1/48) (le_max_iff.mpr h)
