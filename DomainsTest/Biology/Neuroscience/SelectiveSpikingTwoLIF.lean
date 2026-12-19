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

-- A switch at -log 2 gives voltages (1, 1/2) at time zero, not the supplied (0, 0).
-- Even though the first voltage equals threshold and the second satisfies the guard at T = 0,
-- that extrapolation must not certify a hit from rest.
example : let p : TwoArc := ⟨-log 2, 0, 1⟩
    p.voltage 1 2 0 0 = 1 ∧ p.voltage 1 1 0 0 = 1 / 2 ∧
      ¬p.SelectiveHit 1 2 1 1 0 0 1 (1 / 2) 1 0 := by
  let p : TwoArc := ⟨-log 2, 0, 1⟩
  have h : ¬0 ≤ p.switch := not_le.mpr (neg_lt_zero.mpr (log_pos (by norm_num : (1 : ℝ) < 2)))
  have hv (b : ℝ) : p.voltage 1 b 0 0 = b / 2 := by
    unfold TwoArc.voltage
    rw [ite_eq_right h]
    norm_num [p, arc, exp_neg, exp_log]
    ring
  exact ⟨(hv 2).trans (by norm_num), hv 1, fun hit => h hit.1⟩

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
