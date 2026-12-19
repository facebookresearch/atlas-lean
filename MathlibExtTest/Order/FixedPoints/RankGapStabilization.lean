/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.RankGapStabilization

namespace Order

private def clippedIncrement (n : ℕ) : ℕ := min (n + 1) 5

private def localRank (n : ℕ) : ℕ := if n ≤ 5 then n else 0

private theorem clippedIncrement_mono : Monotone clippedIncrement := by
  intro x y h
  unfold clippedIncrement
  omega

private theorem localRank_strict ⦃x y : ℕ⦄ (_ : 2 ≤ x) (hy : y ≤ 5) (h : x < y) :
    localRank x < localRank y := by
  have hx := h.le.trans hy
  simpa [localRank, hx, hy] using h

-- The carrier is infinite and the rank only has to respect the chosen interval.
example : clippedIncrement (clippedIncrement^[3] 2) = clippedIncrement^[3] 2 ∧
    IsLeast {n | 2 ≤ n ∧ clippedIncrement n ≤ n} (clippedIncrement^[3] 2) := by
  exact ⟨iterate_fixed_at_rank_gap (seed := 2) (upper := 5) clippedIncrement
      clippedIncrement_mono (by decide) (by decide) (by decide) localRank localRank_strict,
    iterate_isLeast_prefixed_at_rank_gap (seed := 2) (upper := 5) clippedIncrement
      clippedIncrement_mono (by decide) (by decide) (by decide) localRank localRank_strict⟩

-- The example uses the full gap; its second iterate is not yet fixed.
example : clippedIncrement (clippedIncrement^[2] 2) ≠ clippedIncrement^[2] 2 := by decide

example : ¬ Monotone localRank := by
  intro mono
  exact (by decide : ¬ localRank 5 ≤ localRank 6) (mono (show 5 ≤ 6 by decide))

end Order
