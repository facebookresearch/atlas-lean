/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BettingGrid
import Mathlib.Tactic

open MathlibExt.GameTheory.BettingGrid

example : payoff (2 / 3) (1 / 6) = 5 / 3 := by norm_num [payoff]

-- At N=1 rounding to the nearest probability would choose the strictly worse top row.
example : (∀ y ∈ Set.Icc (0 : ℝ) 1, 1 ≤ payoff 0 y) ∧ payoff 1 1 < 1 := by
  constructor
  · intro y hy; simp [payoff]; linarith [hy.1]
  · norm_num [payoff]

example : ∀ q ∈ Set.Icc (0 : ℝ) 1, (3 / 2 : ℝ) ≤ payoff (1 / 2) q := by
  intro q hq; unfold payoff; linarith [hq.1]
