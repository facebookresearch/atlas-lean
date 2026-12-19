/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LogisticDelayBounds
import Mathlib.Tactic.NormNum

/-! # Logistic delay comparisons for different histories -/

open Domains.Biology.Epidemiology.LogisticDelayEpidemic Real Filter Set
open scoped Topology

example {Φ F : ℝ → ℝ} (h : IsSolution 2 3 4 Φ F) (L : ℝ) (hl : Tendsto F atTop (𝓝 L))
    (hne : L ≠ 0) : L = 2 / 5 := by
  rw [h.delay_limit_eq (by norm_num) (by norm_num) (by norm_num) hl hne]
  norm_num

-- The scaled endemic equilibrium is strictly below the comparison curve after time zero.
example (t : ℝ) (ht : 0 < t) : 1 < 1 / (1 / 2 + 1 / 2 * exp (-t)) := by
  have h := isScaledSolution_one (β := 1) (γ := 1) (τ := 1) (by norm_num)
  have hu := (h.strict_logistic_bound (by norm_num) (by norm_num) (by norm_num)
    (by intros; norm_num) ht).2
  norm_num at hu ⊢
  exact hu

-- Initial value three is already above the ceiling two: the exponential coefficient is negative.
example {f : ℝ → ℝ} (hf : IsScaledSolution 1 1 1 (fun _ => 3) f) (t : ℝ) (ht : 0 < t) :
    0 < f t ∧ f t < 3 / (3 / 2 + (-1 / 2) * exp (-t)) ∧ f t < 3 := by
  have h := hf.strict_logistic_bound (by norm_num) (by norm_num) (by norm_num)
    (by intros; norm_num) ht
  have hm := (hf.scaled_logistic_bounds (by norm_num) (by norm_num) (by norm_num)
    (by intros; norm_num)).1 t ht
  norm_num at h hm ⊢
  exact ⟨h.1, h.2, hm⟩

example {f : ℝ → ℝ} (hf : IsScaledSolution 1 1 1 (fun _ => 3) f) :
    (∀ᶠ t in atTop, f t < 5 / 2) ∧ ¬ Tendsto f atTop (𝓝 0) := by
  have h := hf.scaled_logistic_bounds (by norm_num) (by norm_num) (by norm_num)
    (by intros; norm_num)
  constructor
  · have he := h.2.1 (1 / 2) (by norm_num)
    norm_num at he ⊢
    exact he
  · intro hl
    exact zero_ne_one (h.2.2 0 hl)
