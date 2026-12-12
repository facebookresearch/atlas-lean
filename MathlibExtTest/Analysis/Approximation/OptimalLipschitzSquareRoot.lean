/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.OptimalLipschitzSquareRoot

open Set MathlibExt.Approximation
open scoped NNReal

-- Zero error is possible exactly for an already Lipschitz target.
example {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (K : ℝ≥0) :
    (∃ g : X → ℝ, LipschitzWith K g ∧ ∀ x, |g x - f x| ≤ 0) ↔ LipschitzWith K f := by
  rw [exists_lipschitz_approx_iff]
  simp only [mul_zero, add_zero, sub_le_iff_le_add]
  exact ⟨fun h ↦ LipschitzWith.of_le_add_mul K fun x y ↦ by simpa [add_comm] using h x y,
    fun h x y ↦ by simpa [add_comm] using h.le_add_mul x y⟩

-- With no slope budget the least error is one half, attained by a constant function.
example (e : ℝ) : (∃ g : Icc (0 : ℝ) 1 → ℝ, LipschitzWith 0 g ∧ ∀ x, |g x - Real.sqrt x| ≤ e) ↔
    1 / 2 ≤ e := by rw [sqrt_lipschitz_approx_iff]; norm_num

-- At the transition the bound is attained, not just approached.
example : ∃ g : Icc (0 : ℝ) 1 → ℝ, LipschitzWith (1 / 2) g ∧ ∀ x, |g x - Real.sqrt x| ≤ 1 / 4 := by
  apply (sqrt_lipschitz_approx_iff _ _).mpr; norm_num

-- Increasing the Lipschitz budget to two gives error one sixteenth, but no smaller.
example (e : ℝ) : (∃ g : Icc (0 : ℝ) 1 → ℝ, LipschitzWith 2 g ∧ ∀ x, |g x - Real.sqrt x| ≤ e) ↔
    1 / 16 ≤ e := by rw [sqrt_lipschitz_approx_iff]; norm_num
