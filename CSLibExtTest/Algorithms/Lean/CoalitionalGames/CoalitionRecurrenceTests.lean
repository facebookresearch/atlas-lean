/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.CoalitionRecurrence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the include–exclude recurrence

* One step adds the count of the entry at weight `x - a` and size `c - 1` only when `a ≤ x` and
  `1 ≤ c`, and a zero weight still counts excluding and including the player separately.
* For weights `(4, 2, 1)`, the table after three steps has the entry `1` at `(7, 3)` and `0` at
  `(8, 3)`; the truncated table at cutoff `5` keeps `(5, 2)` and drops `(7, 3)`.
* The listing `0 ↦ 1`, `1 ↦ 2` of the players other than `0` among three players is valid. For
  unit weights, the table after two steps and the direct count `coalitionCount` agree in the bin
  `(1, 1)`, where both are two.
-/

namespace CoalitionRecurrenceTest

open CoalitionCounts

example (F : ℕ → ℕ → ℕ) : includeExcludeStep 3 F 2 1 = F 2 1 := by
  simp [includeExcludeStep]

example (F : ℕ → ℕ → ℕ) : includeExcludeStep 0 F 0 1 = F 0 1 + F 0 0 := by
  simp [includeExcludeStep]

example : includeExcludeTable (fun t => if t = 0 then 4 else if t = 1 then 2 else 1) 3 7 3 = 1 := by
  decide

example : includeExcludeTable (fun t => if t = 0 then 4 else if t = 1 then 2 else 1) 3 8 3 = 0 := by
  decide

example :
    includeExcludeTableTrunc (fun t => if t = 0 then 4 else if t = 1 then 2 else 1) 5 3 5 2 =
      1 := by
  decide

example :
    includeExcludeTableTrunc (fun t => if t = 0 then 4 else if t = 1 then 2 else 1) 5 3 7 3 =
      0 := by
  decide

example : IsPlayerListing (n := 3) 0 (fun t => if t = 0 then 1 else 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    interval_cases t <;> decide
  · intro s hs
    fin_cases s
    · simp at hs
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · intro t₁ t₂ h₁ h₂ h
    interval_cases t₁ <;> interval_cases t₂ <;> simp_all

example : coalitionCount (n := 3) (fun _ => 1) 0 1 1 = 2 := by
  decide

example :
    includeExcludeTable (fun t => (fun _ : Fin 3 => 1) (if t = 0 then 1 else 2)) 2 1 1 =
      coalitionCount (n := 3) (fun _ => 1) 0 1 1 := by
  decide

end CoalitionRecurrenceTest
