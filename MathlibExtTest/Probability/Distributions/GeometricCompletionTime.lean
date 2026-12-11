/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GeometricCompletionTime
import Mathlib.Tactic.NormNum

open ProbabilityTheory MeasureTheory Finset

private def fair : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem fair_ne_zero : fair ≠ 0 := by intro h; norm_num [fair] at h

example (w : Fin 0 → ℕ) : geometricCompletionTime w = 0 := by simp [geometricCompletionTime]

example : (Measure.pi fun _ : Fin 2 => geometricMeasure fair).real
    {w | 1 < geometricCompletionTime w} = 3 / 4 := by
  rw [measureReal_geometricCompletionTime_gt fair_ne_zero]
  norm_num [fair]

example : (∫ w : Fin 2 → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ =>
    geometricMeasure fair) = 8 / 3 := by
  rw [integral_geometricCompletionTime fair_ne_zero]
  norm_num [sum_range_succ, fair, Nat.choose]
