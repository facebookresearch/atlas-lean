/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.NewtonSquareRoot
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Concrete positive, negative and boundary square-root Newton steps -/

open Filter Topology

namespace NewtonSquareRootTest

private noncomputable def orbit (a seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | n + 1 => orbit a seed n - (orbit a seed n ^ 2 - a) / (2 * orbit a seed n)

private lemma step (a seed : ℝ) (n : ℕ) : orbit a seed (n + 1) =
    orbit a seed n - (orbit a seed n ^ 2 - a) / (2 * orbit a seed n) := rfl

-- At zero radicand the step halves every positive seed.
example {t : ℝ} (ht : 0 < t) : t - (t ^ 2 - 0) / (2 * t) = t / 2 := by
  calc
    _ = t ^ 2 / (2 * t) := by
      simpa using (Real.sqrt_newton_step_error (a := 0) le_rfl ht).1
    _ = t / 2 := by field_simp

example {t : ℝ} (ht : 3 ≤ t) : t - (t ^ 2 - 9) / (2 * t) - 3 ≤ (t - 3) / 2 := by
  have hs : √9 = (3 : ℝ) := by norm_num
  simpa only [hs] using (Real.sqrt_newton_step_error (a := 9) (t := t) (by norm_num)
    (by linarith)).2 (by simpa only [hs] using ht)

-- Start below the positive root: the first step overshoots, but the tail is antitone.
example : orbit 4 1 1 = 5 / 2 ∧ (∀ n, (2 : ℝ) ≤ orbit 4 1 (n + 1)) ∧
    Antitone (fun n ↦ orbit 4 1 (n + 1)) := by
  obtain ⟨_, hl, hm⟩ := Real.sqrt_newton_pos_and_antitone_tail (by norm_num : (0 : ℝ) < 4)
    (by norm_num [orbit] : 0 < orbit 4 1 0) (step 4 1)
  refine ⟨by norm_num [orbit], ?_, hm⟩
  norm_num at hl
  exact hl

example : Tendsto (orbit 4 1) atTop (𝓝 2) := by
  have h := Real.sqrt_newton_tendsto_of_ne_zero (by norm_num : (0 : ℝ) < 4)
    (by norm_num [orbit] : orbit 4 1 0 ≠ 0) (step 4 1)
  norm_num [orbit] at h
  exact h

example : Tendsto (orbit 4 (-1)) atTop (𝓝 (-2)) := by
  have h := Real.sqrt_newton_tendsto_of_ne_zero (by norm_num : (0 : ℝ) < 4)
    (by norm_num [orbit] : orbit 4 (-1) 0 ≠ 0) (step 4 (-1))
  norm_num [orbit] at h
  exact h

end NewtonSquareRootTest
