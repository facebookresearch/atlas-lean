/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryWalkSamplingVariance
import Mathlib.Tactic

/-! # Positive and alternating correlation with the same absolute spectral parameter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.2, Theorem 4.22, p. 98, controls tails from a uniform start.
These two-state variance diagnostics and their signed constants are supplied here. -/

open Matrix Finset MathlibExt.Probability.StationaryWalkVariance

private def chain (s : ℝ) : Matrix Bool Bool ℝ := fun i j ↦ if i = j then s else 1 - s
private def sign (i : Bool) : ℝ := if i then 1 else -1

private lemma ds {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) : chain s ∈ doublyStochastic ℝ Bool := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · unfold chain; split <;> linarith
  · cases i <;> simp [chain]
  · cases j <;> simp [chain]

private lemma mode (s : ℝ) : chain s *ᵥ sign = (2 * s - 1) • sign := by
  funext i; cases i <;> simp [mulVec, dotProduct, sign, chain] <;> ring

private lemma moments (s : ℝ) (h : 0 ≤ s) (h' : s < 1) (n : ℕ) :
    sumMoment (chain s) sign n = multiplier (2 * s - 1) (n + 1) := by
  rw [eigen_variance _ (ds h h'.le) _ (by linarith : 2 * s - 1 ≠ 1) (mode s), lag]
  norm_num [dotProduct, sign]

-- Three observations: the actual signed variance is strictly below the absolute-lag envelope.
example : sumMoment (chain (1 / 4)) sign 2 / 9 = 1 / 6 ∧
    sumMoment (chain (3 / 4)) sign 2 / 9 = 11 / 18 := by
  rw [moments _ (by norm_num) (by norm_num), moments _ (by norm_num) (by norm_num)]
  norm_num [multiplier]

example : Filter.Tendsto (fun n ↦ sumMoment (chain (1 / 4)) sign n / (n + 1 : ℝ)) Filter.atTop
    (nhds (1 / 3)) := by
  have h := scaled_limit _ (ds (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)) sign
    (by norm_num : |2 * (1 / 4 : ℝ) - 1| < 1) (mode _)
  norm_num [lag, dotProduct, sign] at h; exact h
