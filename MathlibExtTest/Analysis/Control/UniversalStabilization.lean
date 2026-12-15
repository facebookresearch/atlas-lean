/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.UniversalStabilization

@[expose] public section

open Set MeasureTheory MathlibExt.Analysis.Control.FeedbackCapabilityWanted

namespace MathlibExtTest.Analysis.Control.UniversalStabilization

/-- Non-vacuity: the open-loop unstable plant `f x = 2 x` has generalized Lipschitz quasi-norm
`2 < 3/2 + √2` (take `a = 0` for every `L' > 2`), so one measurable law keeps
`y_{t+1} = 2 y_t + u_t + w_{t+1}` bounded for every bounded noise and every initial value. -/
example : ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
    ∀ W : ℝ, 0 < W → ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) →
    ∀ y u : ℕ → ℝ, (∀ t, u t = h t (fun i => y i)) →
      (∀ t, y (t + 1) = 2 * y t + u t + w (t + 1)) →
      BddAbove (range fun t => |y t| + |u t|) := by
  have h2 : (2 : ℝ) < 3 / 2 + √2 := by
    have : (1 / 2 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨h, hh, H⟩ := exists_feedback_bddAbove_of_lt 2 h2
  refine ⟨h, hh, fun W hW w hw y u hu hy =>
    H W hW (fun x => 2 * x) (fun L' hL' => ⟨0, fun x x' => ?_⟩) w hw y u hu hy⟩
  rw [add_zero, ← mul_sub, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_right hL'.le (abs_nonneg _)

end MathlibExtTest.Analysis.Control.UniversalStabilization
