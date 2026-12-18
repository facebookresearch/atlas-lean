/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BernoulliWidth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Finset MathlibExt.Probability.BernoulliProcessBoundednessAMR127Problem0007Wanted

-- The reflection center need not belong to the family. The shift cancels in the average.
private noncomputable def pair : Finset (Fin 1 → ℝ) := {fun _ => 1, fun _ => 5}

private theorem nonempty_pair : pair.Nonempty := ⟨fun _ => 1, by simp [pair]⟩

private theorem pair_width : bernoulliSup pair nonempty_pair = 2 := by
  rw [bernoulliSup_eq_radius nonempty_pair (fun _ => 3)]
  · apply le_antisymm
    · apply (sup'_le_iff _ _).mpr
      intro t ht
      simp only [pair, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num
    · norm_num
      exact ⟨fun _ => 1, by simp [pair], by norm_num⟩
  · intro t ht x
    simp only [pair, mem_insert, mem_singleton] at ht ⊢
    rcases ht with rfl | rfl <;> cases hx : x 0
    all_goals
      first
      | solve | left; funext i; fin_cases i; norm_num [hx]
      | right; funext i; fin_cases i; norm_num [hx]

-- The factor two in the coordinate bound cannot be decreased.
example : |(1 : ℝ) - 5| = 2 * bernoulliSup pair nonempty_pair := by
  rw [pair_width]
  norm_num

-- The coordinates of the deviations may vary with the point, even in high dimension.
example {n : ℕ} {T : Finset (Fin n → ℝ)} (h : (0 : Fin n → ℝ) ∈ T)
    (hs : ∀ t ∈ T, ∃ i, ∀ j, j ≠ i → t j = 0) :
    ∀ t ∈ T, ∑ i, |t i| ≤ 2 * bernoulliSup T ⟨_, h⟩ := by
  have h' := sparse_cover ⟨_, h⟩ h 1 (by
    intro t ht
    obtain ⟨i, hi⟩ := hs t ht
    exact ⟨{i}, by simp, fun j hj => hi j (by simpa using hj)⟩)
  simpa using h'.2
