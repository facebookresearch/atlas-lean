/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.BalancedCaptains
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.BalancedCaptains

namespace MathlibExtTest.GameTheory.BalancedCaptains

private def roster : Finset ℕ := {0, 1, 2, 3}

-- A complementary pair, a smaller individual bonus, and a negative default.
private def points (s : Finset ℕ) : ℤ := if 0 ∈ s ∧ 1 ∈ s then 12 else if 2 ∈ s then 3 else -3
private def score (s : Finset ℕ) : ℝ := points s

private theorem tested (A R : Finset ℕ) (r b : ℕ) (hc : r + b = R.card) (v : ℤ)
    (hv : ∑ T ∈ R.powersetCard r, points (A ∪ T) = v) :
    value score A R r b = (v : ℝ) / R.card.choose r := by
  rw [value_eq_slice _ _ _ _ _ hc]; simp only [score, ← Int.cast_sum, hv]

-- Exactly six equiprobable two-member teams enter the opening mean, not sixteen subsets.
example : value score ∅ roster 2 2 = 5 / 2 := by
  rw [tested _ _ _ _ (by decide) 15 (by decide +kernel)]
  norm_num [show roster.card.choose 2 = 6 by decide]

-- A red first card allows a pick with continuation 4; a blue first card allows the same
-- choice with continuation 1. The deck in each successor now has unequal color counts.
example : value score {0} (roster.erase 0) 1 2 = 4 ∧
    value score ∅ (roster.erase 0) 2 1 = 1 ∧
    value score {2} (roster.erase 2) 1 2 = 3 ∧
    value score ∅ (roster.erase 2) 2 1 = 2 := by
  rw [tested {0} _ _ _ (by decide) 12 (by decide +kernel),
    tested ∅ (roster.erase 0) _ _ (by decide) 3 (by decide +kernel),
    tested {2} _ _ _ (by decide) 9 (by decide +kernel),
    tested ∅ (roster.erase 2) _ _ (by decide) 6 (by decide +kernel)]
  norm_num [show (roster.erase 0).card = 3 by decide, show (roster.erase 2).card = 3 by decide,
    Nat.choose]

-- If only red cards remain, red gets the entire remaining roster, regardless of the pick order.
example : value score ∅ roster 4 0 = 12 ∧ value score ∅ roster 0 4 = -3 := by
  rw [tested ∅ roster 4 0 (by decide) 12 (by decide +kernel),
    tested ∅ roster 0 4 (by decide) (-3) (by decide +kernel)]
  norm_num [show roster.card = 4 by decide]

example : value score ∅ ∅ 0 0 = -3 := by
  rw [balanced_value score ∅ 0 (by decide)]; simp [score, points]

#print axioms MathlibExt.GameTheory.BalancedCaptains.balanced_value
#print axioms MathlibExt.GameTheory.BalancedCaptains.common_optimal_picks

end MathlibExtTest.GameTheory.BalancedCaptains
