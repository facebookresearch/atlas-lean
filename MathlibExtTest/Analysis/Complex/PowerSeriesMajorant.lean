/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.PowerSeriesMajorant

open Complex Metric

-- Concrete tail bound at radius one half after the constant, linear, and quadratic terms.
example {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ}
    (hs : HasSum (fun n => c n * (1 / 2 : ℂ) ^ n) s) :
    ‖s - ∑ n ∈ Finset.range 3, c n * (1 / 2 : ℂ) ^ n‖ ≤ 1 / 4 := by
  have h := norm_power_series_remainder_le hc (z := (1 / 2 : ℂ)) (by norm_num) hs 3
  norm_num at h ⊢
  exact h

-- The center gives the coefficient bound itself.
example {f : ℂ → ℂ} {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n => c n * z ^ n) (f z)) : ‖f 0‖ ≤ 1 := by
  simpa using norm_le_of_unit_bounded_power_series hc hs 0 (by simp)

-- Pointwise sharpness is not restricted to a positive real argument.
example : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧ ‖f (I / 2)‖ = 2 := by
  obtain ⟨f, _, hf, _, _, he⟩ := exists_power_series_attaining_geometric_bound (z := I / 2)
    (by norm_num [mem_ball_zero_iff])
  exact ⟨f, hf, by norm_num at he; exact he⟩
