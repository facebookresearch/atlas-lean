/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.OscillatingEndpoint

open Real Set

example : HasDerivAt (fun t : ℝ => t * sin (log t)) 1 1 := by
  simpa using hasDerivAt_mul_sin_log (x := 1) zero_lt_one

example : |deriv (fun t : ℝ => t * sin (log t)) (1 / 2)| ≤ 2 :=
  abs_deriv_mul_sin_log_le_two (by constructor <;> norm_num)

example : ContinuousWithinAt (fun t : ℝ => t * sin (log t)) (Ico 0 1) 0 :=
  continuousOn_mul_sin_log_Ico 0 (by simp)

example : ¬ DifferentiableWithinAt ℝ (fun t : ℝ => t * sin (log t)) (Ico 0 1) 0 :=
  not_differentiableWithinAt_extension_mul_sin_log (fun _ _ => rfl)

-- Even if we are free to choose the endpoint value, there is no differentiable extension.
example : ¬ ∃ g : ℝ → ℝ, EqOn g (fun t => t * sin (log t)) (Ioo 0 1) ∧
    DifferentiableWithinAt ℝ g (Ico 0 1) 0 :=
  fun ⟨_, h, hd⟩ => not_differentiableWithinAt_extension_mul_sin_log h hd

-- Recover the textbook's existential bound from the concrete bound in the counterexample.
example : ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioo 0 1) ∧
    (∃ M : ℝ, ∀ x ∈ Ioo 0 1, |deriv f x| ≤ M) ∧ ContinuousOn f (Ico 0 1) ∧
    ¬ DifferentiableWithinAt ℝ f (Ico 0 1) 0 := by
  obtain ⟨f, hd, hbound, hc, hn⟩ := exists_bounded_deriv_not_differentiableWithinAt_endpoint
  exact ⟨f, hd, ⟨2, hbound⟩, hc, hn⟩
