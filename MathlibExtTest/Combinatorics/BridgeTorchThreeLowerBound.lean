/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchThreeLowerBound
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.BridgeTorchGeneralizations

-- At seven people the bound is 50/3 and the integer cost 17 is attained.
private def sevenPersonSchedule : List (Finset ℕ) :=
  [{1, 2, 3}, {1}, {5, 6, 7}, {2}, {1, 2, 4}]

example : scheduleCost sevenPersonSchedule = 17 := by decide

example : (50 / 3 : ℝ) ≤ scheduleCost sevenPersonSchedule := by
  have h : IsBridgeSchedule 3 7 sevenPersonSchedule := by
    unfold IsBridgeSchedule
    decide
  convert scheduleCost_three_lower_bound 7 le_rfl sevenPersonSchedule h using 1
  norm_num

-- The first return uses two people, and the schedule does not simply undo a forward move.
private def pairReturnSchedule : List (Finset ℕ) :=
  [{1, 2, 3}, {1, 2}, {1, 2, 4}, {1}, {6, 7, 8}, {2}, {1, 2, 5}]

example : scheduleCost pairReturnSchedule = 25 := by decide

example : (127 / 6 : ℝ) ≤ scheduleCost pairReturnSchedule := by
  have h : IsBridgeSchedule 3 8 pairReturnSchedule := by
    unfold IsBridgeSchedule
    decide
  convert scheduleCost_three_lower_bound 8 (by decide) pairReturnSchedule h using 1
  norm_num

end MetaMathlibExt.BridgeTorchGeneralizations
