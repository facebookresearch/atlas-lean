/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.TwoLayerSegmentCrossing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! A crossing inside the strip and a meeting confined to its upper boundary. -/

open TwoLayerDrawing

example : ∃! t : ℚ, 0 < t ∧ t < 1 ∧ position 0 4 t = position 3 1 t :=
  crossing_iff (by norm_num : (0:ℚ) < 3) |>.mpr (by norm_num)
example : position (0:ℚ) 4 (1/2) = position 3 1 (1/2) := by norm_num [position]
example : ¬ ∃! t : ℚ, 0 < t ∧ t < 1 ∧ position 0 2 t = position 3 2 t := by
  rw [crossing_iff (by norm_num : (0:ℚ) < 3)]; exact lt_irrefl _
