/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SelfRegulatingGeneMoments
import Mathlib.Tactic.NormNum

/-! # Boundary cases for total and free counts -/

open SelfRegulatingGene

-- The upper occupancy bound at zero production while bound is one, not a division by zero.
example {p : ℝ} {u b : ℕ → ℝ} (h : Stationary 2 0 1 1 1 p u b) : 1 / 3 ≤ p ∧ p ≤ 1 := by
  have hb := occupancy_bounds h
  norm_num at hb
  exact hb

-- A genuine stationary law has a protected molecule and mean total count 3/2.
example : ∃ u b : ℕ → ℝ, Stationary 1 1 1 1 1 (1 / 2) u b ∧ b 0 = 0 ∧
    (∑' n : ℕ, (n : ℝ) * (u n + b n)) = 3 / 2 := by
  obtain ⟨u, b, h, _⟩ := unit_rate_bound_total_counterexample
  refine ⟨u, b, h, h.bound_zero, ?_⟩
  rw [(first_moments h).1]
  norm_num

-- Computing the next order exercises both recursions and the bound row's index shift.
example {u b : ℕ → ℝ} (h : Stationary 1 1 1 1 1 (1 / 2) u b) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * u n) = 1 ∧
    (∑' n : ℕ, (n : ℝ) ^ 2 * (u n + b n)) = 7 / 2 := by
  obtain ⟨hu, ht⟩ := (moment_recursions h 1).2
  obtain ⟨hT, hU⟩ := first_moments h
  obtain ⟨su, sb⟩ := (moment_recursions h 1).1
  simp only [pow_one] at su sb
  have hb : (∑' n : ℕ, (n : ℝ) * b n) = 1 := by
    simp_rw [mul_add] at hT
    rw [su.tsum_add sb] at hT
    linarith only [hT, hU]
  norm_num [h.mass.1.tsum_eq, h.mass.2.tsum_eq, hT, hU, hb] at hu ht
  exact ⟨hu, ht⟩
