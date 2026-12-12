/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreeFirmAdvertisingTimes
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.ThreeFirmAdvertisingTimes

open MathlibExt.GameTheory.AdvertisingTimes

-- The two colliders, not the lone third firm, forfeit their profits. Both slot rewards occur.
example : profit true true false = 0 ∧ profit false true true = 3 ∧
    profit true false false = 2 := by norm_num [profit]

-- Weight all eight schedules with three unequal probabilities, independently of the closed form.
example : expected (1 / 4) (1 / 2) (2 / 3) = 5 / 6 := by norm_num [expected, profit]

-- The third firm earns zero whatever it does when its rivals already occupy opposite slots.
example (r : ℝ) (hr : r ∈ Set.Icc 0 1) : IsNash 0 1 r ∧ expected r 0 1 = 0 := by
  exact ⟨(isNash_iff ..).mpr ⟨by constructor <;> norm_num, by constructor <;> norm_num, hr,
    .inr ⟨.inl rfl, .inr (.inl rfl)⟩⟩, by rw [expected_eq]; ring⟩

-- One pure firm and two genuinely mixed rivals are not a boundary equilibrium. Holding the
-- pure evening firm and the other fair rival fixed, an interior firm gains by choosing morning.
example : ¬ IsNash 0 (1 / 2) (1 / 2) := by
  intro h
  have H := h.2.2.2.2.1 1 (by constructor <;> norm_num)
  norm_num [expected_eq] at H

example : IsNash (√6 - 2) (√6 - 2) (√6 - 2) ∧ ¬ IsNash (1 / 2) (1 / 2) (1 / 2) := by
  rw [symmetric_iff, symmetric_iff]
  refine ⟨rfl, fun h => ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]

end MathlibExtTest.GameTheory.ThreeFirmAdvertisingTimes
