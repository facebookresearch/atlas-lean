/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Kernel.MarkedUpdate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Deterministic and random marks -/

@[expose] public section

open MeasureTheory ProbabilityTheory

example : Kernel.markedUpdate (Kernel.id : Kernel ℝ ℝ) (fun p => p.1 - p.2)
    (by fun_prop) = Kernel.const ℝ (Measure.dirac 0) := by
  ext x B hB
  simp [Kernel.markedUpdate_apply, Kernel.id_apply, Measure.map_dirac' (by fun_prop :
    Measurable fun u : ℝ => x - u)]

example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous fun x => ∫ y, Real.sin y ∂Kernel.markedUpdate (Kernel.const ℝ μ)
      (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) x :=
  Kernel.continuous_integral_markedUpdate_const μ (by fun_prop)
    (ae_of_all _ fun _ => continuous_id.add continuous_const) Real.continuous_sin
    (fun y => by rw [Real.norm_eq_abs, abs_le]; exact ⟨Real.neg_one_le_sin y, Real.sin_le_one y⟩)
