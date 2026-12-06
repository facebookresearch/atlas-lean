/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchGeneralizationsExistsOptimalScheduleThreeFastestReturns
import MathlibExt.Combinatorics.BridgeTorchThreeInitialValues

/-! # Tests for optimal schedules with fastest single returns

The existence theorem yields an optimal six-person schedule with singleton returns.
Concrete schedules check two returns by person 1 and a return by person 2 when person 1
is on the left bank.

Statements from Thang Pang Ern and Gerard Sayson, "Some Generalizations of the
Bridge and Torch Problem", *Journal of Integer Sequences* 29 (2026),
Article 26.5.6 (<https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.html>).
-/

namespace MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsExistsOptimalScheduleThreeFastestReturns

open MetaMathlibExt.BridgeTorchGeneralizations

example : ∃ σ, IsBridgeSchedule 3 6 σ ∧ scheduleCost σ = 14 ∧
    ∀ (i : ℕ) (hi : i < σ.length), Odd i → (σ[i]).card = 1 := by
  obtain ⟨σ, hσ, hc, hr⟩ := exists_optimal_schedule_three_fastest_returns 6 (by decide)
  obtain ⟨_, _, _, _, _, h6⟩ := bridgeTime_three_initial_values
  refine ⟨σ, hσ, h6 ▸ hc, ?_⟩
  intro i hi hodd
  obtain ⟨p, hp, _⟩ := hr i hi hodd
  simp [hp]

example :
    let σ : List (Finset ℕ) := [{1, 2}, {1}, {1, 3, 4}, {1}, {1, 5, 6}]
    IsBridgeSchedule 3 6 σ ∧ scheduleCost σ = bridgeTime 3 6 ∧
      rightBank 6 (σ.take 1) = {1, 2} ∧
      rightBank 6 (σ.take 3) = {1, 2, 3, 4} ∧
      (∀ q ∈ rightBank 6 (σ.take 1), 1 ≤ q) ∧
      (∀ q ∈ rightBank 6 (σ.take 3), 1 ≤ q) := by
  obtain ⟨_, _, _, _, _, h6⟩ := bridgeTime_three_initial_values
  rw [h6]
  unfold IsBridgeSchedule
  decide

example :
    let σ : List (Finset ℕ) := [{1, 2, 3}, {1}, {5, 6, 7}, {2}, {1, 2, 4}]
    IsBridgeSchedule 3 7 σ ∧ σ[3] = {2} ∧
      rightBank 7 (σ.take 3) = {2, 3, 5, 6, 7} ∧
      (∀ q ∈ rightBank 7 (σ.take 3), 2 ≤ q) := by
  unfold IsBridgeSchedule
  decide

end MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsExistsOptimalScheduleThreeFastestReturns
