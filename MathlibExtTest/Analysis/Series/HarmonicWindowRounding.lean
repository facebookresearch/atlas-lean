/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.HarmonicWindowRounding
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum

/-! # Fixed offsets, exact midpoints, variable targets and optimality -/

open Filter Topology Real Set

namespace HarmonicWindowRoundingTest

-- Lebl I v6.3, §2.5, Exercise 2.5.12, p. 98: every fixed offset gives a vanishing
-- absolute increment, although the sequence of harmonic numbers is not Cauchy.
example : (∀ k : ℕ, Tendsto (fun n : ℕ ↦ |(harmonic (n + k) : ℝ) - harmonic n|) atTop (𝓝 0)) ∧
    ¬ CauchySeq (fun n : ℕ ↦ (harmonic n : ℝ)) := by
  constructor
  · intro k
    suffices h : Tendsto (fun n : ℕ ↦ (harmonic (n + k) : ℝ) - harmonic n) atTop (𝓝 0) by
      simpa using h.abs
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
      have hh := ih.add h
      simpa [← Nat.add_assoc, harmonic_succ, one_div, add_sub_right_comm, Function.comp_def]
        using hh
  · intro h
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h
    apply not_tendsto_atTop_of_tendsto_nhds ha
    simpa [harmonic, one_div] using tendsto_sum_range_one_div_nat_succ_atTop

-- Both sides of the cutoff: a tie at half the first increment rounds to the empty block;
-- three quarters after start zero rounds to the single first term.
example : harmonicWindowWidth 0 (1 / 2) = 0 ∧ harmonicWindowWidth 0 (3 / 4) = 1 := by
  have lower : ¬ harmonicWindowWidth 0 (3 / 4) ≤ 0 := by
    rw [harmonicWindowWidth_le_iff]; norm_num [harmonic_succ]
  have upper : harmonicWindowWidth 0 (3 / 4) ≤ 1 := by
    rw [harmonicWindowWidth_le_iff]; norm_num [harmonic, Finset.sum_range_succ]
  have tie : harmonicWindowWidth 0 (1 / 2) ≤ 0 := by
    rw [harmonicWindowWidth_le_iff]; norm_num [harmonic_succ]
  exact ⟨by omega, by omega⟩

-- Starting later and rounding larger targets can be done without ever decreasing the width.
example (u : ℕ → ℝ) (hu : Monotone u) (hpos : ∀ n, 0 ≤ u n) :
    ∃ w : ℕ → ℕ, Monotone w ∧ ∀ n, |((harmonic (n + w n) : ℝ) - harmonic n) - u n| ≤
      1 / (2 * ((n : ℝ) + 1)) := by
  refine ⟨fun n ↦ harmonicWindowWidth n (u n), fun _ _ h ↦
    harmonicWindowWidth_monotone_and_nearest.1 (show (_, _) ≤ (_, _) from ⟨h, hu h⟩), ?_⟩
  intro n
  obtain ⟨k, hk⟩ := (isLeast_harmonic_window_radius n).1 _ (hpos n)
  exact (harmonicWindowWidth_monotone_and_nearest.2 n (u n) k).trans hk

-- Uniform error 1/8 at start three is attained as a guarantee; every smaller radius fails.
example : (∀ y ≥ 0, ∃ k : ℕ, |((harmonic (3+k) : ℝ) - harmonic 3) - y| ≤ 1 / 8) ∧
    ∀ R < (1 / 8 : ℝ), ∃ y ≥ 0, ∀ k : ℕ, R < |((harmonic (3+k) : ℝ) - harmonic 3) - y| := by
  have h := isLeast_harmonic_window_radius 3
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, show (2 : ℝ) * (3 + 1) = 8 by norm_num] at h
  refine ⟨h.1, fun R hR ↦ ?_⟩
  by_contra! hn
  exact hR.not_ge (h.2 hn)

-- Negative targets are outside the uniform guarantee, but the nearest-window selector is
-- still defined there and returns zero.
example (n : ℕ) {y : ℝ} (hy : y ≤ 0) : harmonicWindowWidth n y = 0 := by
  apply Nat.le_zero.mp
  rw [harmonicWindowWidth_le_iff]
  simp only [Nat.add_zero, zero_add, sub_self, harmonic_succ, Rat.cast_add, add_sub_cancel_left]
  exact hy.trans (by positivity)

end HarmonicWindowRoundingTest
