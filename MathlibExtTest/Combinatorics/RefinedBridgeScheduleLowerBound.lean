/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RefinedBridgeScheduleLowerBound
import all MathlibExt.Combinatorics.BridgeTorchTwo

/-! # Lower bounds for schedules with nonstandard crossings -/

namespace MetaMathlibExt.BridgeTorchGeneralizations

-- The odd-n instance attains the strengthened bound with a singleton forward move.
example :
    let σ : List (Finset ℕ) := [{1}, {1}, {1,2}, {1}, {1,3}]
    IsBridgeSchedule 2 3 σ ∧ scheduleCost σ = 8 ∧
      ((forwardCrossings σ).countP fun A => decide (1 ∈ A)) = 3 ∧
      ((returnCrossings σ).countP fun A => decide (A.card = 2)) = 0 ∧
      ((forwardCrossings σ).countP fun A => decide (A.card = 1)) = 1 := by
  dsimp only
  unfold IsBridgeSchedule
  decide +kernel

-- The even-n instance activates both penalties: 11 + 2 - 4 + 4 + 3 = 16 ≤ 17.
example :
    let σ : List (Finset ℕ) := [{1,2}, {1,2}, {1}, {1}, {1,2}, {1}, {3,4}, {2}, {1,2}]
    IsBridgeSchedule 2 4 σ ∧ scheduleCost σ = 17 ∧
      ((forwardCrossings σ).countP fun A => decide (1 ∈ A)) = 4 ∧
      ((returnCrossings σ).countP fun A => decide (A.card = 2)) = 1 ∧
      ((forwardCrossings σ).countP fun A => decide (A.card = 1)) = 1 := by
  dsimp only
  unfold IsBridgeSchedule
  decide +kernel

example : (8 : ℤ) ≤ scheduleCost ([{1}, {1}, {1,2}, {1}, {1,3}] : List (Finset ℕ)) := by
  let σ : List (Finset ℕ) := [{1}, {1}, {1,2}, {1}, {1,3}]
  have hv : IsBridgeSchedule 2 3 σ := by unfold IsBridgeSchedule; decide
  have ht := bridgeTime_add_five 3 (by decide)
  have hw : totalWeight 3 = 11 := by decide
  have hopt : bridgeTime 2 3 = 6 := by omega
  have hs := scheduleCost_two_lower_bound 3 (by decide) σ hv
  rw [hopt] at hs
  exact hs

end MetaMathlibExt.BridgeTorchGeneralizations
