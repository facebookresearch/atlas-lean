/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.HarmonicExtensionLogBound

open MetaMathlibExt Real

-- Check the boundary independently: the integral is H₄ = 25/12, and the
-- right-hand side exceeds 25/12 using rational bounds on π and log 2.
example : harmonicExtension 4 < 2 * log 4 / (1 + 6 / (π ^ 2 * 4)) := by
  have hvalue : harmonicExtension 4 = (harmonic 4 : ℝ) := by
    simpa only [Nat.cast_ofNat] using harmonicExtension_natCast 4
  rw [hvalue, show (harmonic 4 : ℝ) = 25 / 12 by norm_num]
  apply (lt_div_iff₀ (by positivity)).2
  have hπ : (36 : ℝ) ≤ π ^ 2 * 4 := by nlinarith [pi_gt_three]
  have hcorr : 6 / (π ^ 2 * 4) ≤ (1 / 6 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  rw [log_four_eq]
  linarith [log_two_gt_d9]

-- Exercise the public theorem at a nonintegral input.
example : harmonicExtension (9 / 2) < 2 * log (9 / 2) / (1 + 6 / (π ^ 2 * (9 / 2))) :=
  harmonicExtension_lt_two_log (9 / 2) (by norm_num)
