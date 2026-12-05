/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.NormalExponentialSaddlepoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression tests for the normal–exponential saddlepoint -/

open MathlibExt.Probability.NormalExponential

/-- At the mean the tilt vanishes for all admissible parameters. -/
example (μ : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) : saddlepoint μ v α (μ + α) = 0 := by
  have h0 : (0 : ℝ) < 1 / α := one_div_pos.mpr ha
  symm
  apply (saddlepoint_iff μ (μ + α) hv ha).mp
  exact ⟨h0, by rw [(hasDerivAt_cumulant μ v ha h0).deriv]; simp [tiltedScale]⟩

/-- Unit variance and scale, above the mean: `3/4` solves the score, while the larger root `5`
is on the wrong side of the pole. -/
example : saddlepoint 0 1 1 (19 / 4) = 3 / 4 ∧
    5 + tiltedScale 1 5 = 19 / 4 ∧ ¬ ((5 : ℝ) < 1 / 1) := by
  constructor
  · symm
    apply (saddlepoint_iff 0 (19 / 4) (v := 1) (α := 1) (by norm_num) (by norm_num)).mp
    have ht : (3 / 4 : ℝ) < 1 / 1 := by norm_num
    exact ⟨ht, by rw [(hasDerivAt_cumulant 0 1 (by norm_num) ht).deriv]; norm_num [tiltedScale]⟩
  · norm_num [tiltedScale]

/-- A negative tilt with nonzero location and nonunit variance and scale. -/
example : saddlepoint 2 3 (1 / 2) (-15 / 4) = -2 := by
  symm
  apply (saddlepoint_iff 2 (-15 / 4) (v := 3) (α := 1 / 2) (by norm_num) (by norm_num)).mp
  have ht : (-2 : ℝ) < 1 / (1 / 2) := by norm_num
  exact ⟨ht, by rw [(hasDerivAt_cumulant 2 3 (by norm_num) ht).deriv]; norm_num [tiltedScale]⟩

/-- At a nonzero tilt the fifth derivative retains its factorial and the pole denominator. -/
example : iteratedDeriv 5 (cumulant 7 3 1) (1 / 2) = 768 := by
  convert iteratedDeriv_add_three 2 7 3 (α := 1) (t := 1 / 2) (by norm_num) (by norm_num)
    using 1
  norm_num [Nat.factorial, tiltedScale]

/-- At the mean with unit variance and scale the log correction is `+1/12`. Omitting it or using
only the fourth derivative gives a different answer. -/
example : Real.log (densityApprox 0 1 1 1) = 1 / 12 - Real.log (4 * Real.pi) / 2 := by
  have ht : saddlepoint 0 1 1 1 = 0 := by
    norm_num [saddlepoint]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), sub_self]
  simp only [log_densityApprox 0 1 (v := 1) (α := 1) (by norm_num) (by norm_num), ht]
  norm_num [tiltedScale, show 2 * Real.pi * 2 = 4 * Real.pi by ring] <;> ring
