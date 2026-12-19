/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MovingCoordinateInput
import Mathlib.Tactic.NormNum

open Filter Topology

-- At a concrete contraction factor, each input coordinate tends to zero but no
-- output coordinate tends to zero.
example : ∃ (A : ℕ → ((ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))) (e x : ℕ → ℕ → ℝ),
    (∀ (k : ℕ) (u : ℕ → ℝ) (M : ℝ), (∀ i, |u i| ≤ M) → ∀ i, |A k u i| ≤ (1 / 2) * M) ∧
    x 0 = 0 ∧ (∀ k, x (k + 1) = A k (x k) + e k) ∧
    (∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) ∧
    ∀ i, ¬ Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  obtain ⟨A, e, _, x, _, contraction, _, vanish, _, _, _, hzero, hstep, _, lower⟩ :=
    exists_pointwise_vanishing_input_with_nonvanishing_response (ρ := 1 / 2)
      (by norm_num) (by norm_num)
  refine ⟨A, e, x, contraction, hzero, hstep, vanish, fun i h ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  have small := hN (N + 2) (Nat.le_add_right _ _)
  rw [Real.dist_eq, sub_zero] at small
  exact (not_lt_of_ge ((lower N i).trans (le_abs_self _))) small
