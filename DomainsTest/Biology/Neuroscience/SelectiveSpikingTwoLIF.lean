/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SelectiveSpikingTwoLIF
import Mathlib.Tactic.NormNum

open SelectiveSpiking Real

-- The input takes its right-hand value at the switching instant.
example : (TwoArc.mk (log (9 / 8)) 0 1).current (log (9 / 8)) = 1 := by
  simp [TwoArc.current]

-- Check the competitor's off-arc endpoint from the voltage formula itself.
example : (TwoArc.mk (log (9 / 8)) 0 1).voltage 1 2 (3 / 4) (log (9 / 8)) = 2 / 3 := by
  norm_num [TwoArc.voltage, arc, exp_neg, exp_log]

-- At its own switching instant the proposed strategy is still short of threshold.
example : (TwoArc.mk (log (5 / 4)) 1 (1 / 2)).voltage 2 8 0 (log (5 / 4)) = 36 / 25 := by
  have he : -(2 * log (5 / 4 : ℝ)) = -(log (5 / 4)) + -(log (5 / 4)) := by ring
  norm_num [TwoArc.voltage, arc, he, exp_add, exp_neg, exp_log]

-- On the closed guard boundary the voltage is allowed to equal one.
example : (TwoArc.mk (log (5 / 4)) 1 (1 / 2)).voltage 1 2 (3 / 4) (log (5 / 4)) = 1 := by
  norm_num [TwoArc.voltage, arc, exp_neg, exp_log]
