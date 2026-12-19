/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff

/-! Tests for the smooth cutoff and the Schwartz function `fCutSchwartz` built from a radial
profile. -/

open MathlibExt.RadialSchwartz

-- The cutoff vanishes on `r ≤ -1` and is `1` on `r ≥ 0`.
example : cutoffC (-2) = 0 := cutoffC_eq_zero_of_le (by norm_num)

example : cutoffC 3 = 1 := cutoffC_eq_one_of_nonneg (by norm_num)

-- `fCutSchwartz f` agrees with the profile `f` on `r ≥ 0`.
example (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_decay : ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    {r : ℝ} (hr : 0 ≤ r) : fCutSchwartz f hf hf_decay r = f r :=
  fCut_apply_of_nonneg f hr
