/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.AlternatingNullMagnitudes

/-! # Realizability, indexing, and ordinary divergence -/

open Filter Topology Real

namespace AlternatingNullMagnitudesTest

-- Since the increments vanish, every even partial sum may be zero despite strict positivity.
example : ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n,
    ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ (k + 1) * a (k + 1) = 0 := by
  apply (exists_pos_null_alternating_even_iff (fun _ ↦ 0)).2
  simp

-- A constant nonzero increment rules out a linear target even though it starts at zero.
example : ¬ ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n,
    ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ (k + 1) * a (k + 1) = (n : ℝ) := by
  intro ha
  have h := ((exists_pos_null_alternating_even_iff (fun n ↦ (n : ℝ))).1 ha).2
  have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add_one, add_sub_cancel_left] using h
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  norm_num at he

-- The other obstruction is the empty sum: even constant targets need to start at zero.
example : ¬ ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n,
    ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ (k + 1) * a (k + 1) = 1 := by
  intro ha
  have h := ((exists_pos_null_alternating_even_iff (fun _ ↦ 1)).1 ha).1
  norm_num at h

-- With the book's first sign negative, the first pair contributes +1 and the second +1/2.
example : (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ (k + 1) * pairedHarmonicMagnitude (k + 1)) = 3 / 2 := by
  norm_num [Finset.sum_range_succ, pairedHarmonicMagnitude]

-- The counterexample violates monotone decrease in every pair, not just at the start.
example (n : ℕ) : pairedHarmonicMagnitude (2 * n + 1) < pairedHarmonicMagnitude (2 * n + 2) := by
  have h := (div_lt_div_iff_of_pos_right (show 0 < (n : ℝ) + 1 by positivity)).2
    (show (1 : ℝ) < 2 by norm_num)
  simpa [pairedHarmonicMagnitude, Nat.add_mod, show (2 * n + 1) / 2 = n by omega] using h

-- Literal exercise: there is no finite limit of the ordinary partial sums.
example : ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ ¬ ∃ L : ℝ,
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * a (k + 1)) atTop (𝓝 L) := by
  obtain ⟨hp, hz, hi⟩ := pairedHarmonicMagnitude_divergence
  refine ⟨pairedHarmonicMagnitude, hp, hz, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL hi

end AlternatingNullMagnitudesTest
