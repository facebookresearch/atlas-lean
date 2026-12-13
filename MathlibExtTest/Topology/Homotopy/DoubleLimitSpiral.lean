/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DoubleLimitSpiral
import Mathlib.Tactic

noncomputable section
open Set Metric Topology LimitSpiral

-- The maps really add their times, on the dense thread and on both ends.
example (s t : ℝ) (z : locus) : shift t (shift s z) = shift (s + t) z := by
  rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
  · simp only [shift_thread, add_assoc]
  · rw [shift_rim, shift_rim, shift_rim, Circle.exp_add]; congr 1; ac_rfl

-- The inner and outer circles are sent to their own one-radian rotations, without a swap.
example (b : Bool) (c : Circle) : direction (shift 1 (rim b c)) = Circle.exp 1 * c := by
  rw [shift_rim, direction_rim]

end
