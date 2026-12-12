/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianResettingOptimum
import Mathlib.Tactic

/-! # Tests for the optimum of the Brownian resetting mean-time formula -/

open ProbabilityTheory.BrownianResetting Real Set

namespace MathlibExtTest.Probability.BrownianResetting

-- Zero also solves the balance equation. It is not the positive minimizing root.
example : (0 : ℝ) / 2 = 1 - exp (-0) ∧ optimalFactor ≠ 0 ∧
    (∀ z : ℝ, 0 < z → (z / 2 = 1 - exp (-z) ↔ z = optimalFactor)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hb, huniq, _⟩ := reducedTime_optimum
  exact ⟨by simp, ne_of_gt (by linarith [hb.1]), huniq⟩

-- The reduced time is falling at 1 and rising at 2. Its stationary point is a strict minimum.
example : deriv reducedTime 1 < 0 ∧ 0 < deriv reducedTime 2 ∧
    0 < deriv (deriv reducedTime) optimalFactor := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hb, _, _, hn, hp, _, h₂⟩ := reducedTime_optimum
  exact ⟨hn _ (by norm_num) (by linarith [hb.1]), hp _ (by linarith [hb.2]), h₂⟩

-- With D=2 and x=4 the optimum rate is z²/8; the minimum time scales in the opposite direction.
example : let a := optimalFactor
    meanTime 2 4 (a ^ 2 / 8) = 8 / (a * (2 - a)) ∧
      meanTime 2 4 (a ^ 2 / 8) < meanTime 2 4 1 := by
  intro a
  obtain ⟨_, _, hval, hmin, hb, _⟩ := optimal_rate (D := 2) (x := 4) (by norm_num) (by norm_num)
  have he : optimalFactor ^ 2 * 2 / 4 ^ 2 = a ^ 2 / 8 := by dsimp only [a]; ring
  rw [he] at hval hmin
  have ha := (abs_lt.mp hb).2
  refine ⟨by simpa only [a, show (4 : ℝ) ^ 2 / 2 = 8 by norm_num] using hval,
    hmin 1 (by norm_num) ?_⟩
  dsimp only [a]; linarith

-- Setting r = D/x² gives z = 1, with reduced time g(1) = e − 1.
example {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    meanTime D x (D / x ^ 2) = x ^ 2 / D * (exp 1 - 1) := by
  have h := (optimal_rate hD hx).2.1 (D / x ^ 2) (by positivity)
  have hs : D / x ^ 2 / D = (1 / x) ^ 2 := by field_simp
  rw [hs, sqrt_sq (by positivity), one_div_mul_cancel hx.ne'] at h
  simpa [reducedTime] using h

end MathlibExtTest.Probability.BrownianResetting
