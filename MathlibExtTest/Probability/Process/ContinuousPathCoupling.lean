/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousPathCoupling
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # An exactly coupled deterministic continuous path -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

example (x : C(ℝ≥0, ℝ)) : HasContinuousPathLimit (Ω := fun _ => Unit)
    (fun _ => diracProba ()) (fun _ t _ => x t) (diracProba x) := by
  refine ⟨fun _ => diracProba ((), x), fun _ => ?_, fun T ε hε => ?_⟩
  · constructor <;> apply ProbabilityMeasure.toMeasure_injective <;>
      simp [diracProba, ProbabilityMeasure.toMeasure_map]
  · have hzero : (diracProba ((), x) : Measure (Unit × C(ℝ≥0, ℝ)))
        {z | ∃ t ≤ T, ε < dist (x t) (z.2 t)} = 0 := by
      simp [diracProba, Measure.dirac_apply, Set.indicator_of_notMem,
        show ¬ ∃ t ≤ T, ε < dist (x t) (x t) by simp [hε.not_gt]]
    simpa only [hzero] using (tendsto_const_nhds (x := (0 : ENNReal)) (f := atTop : Filter ℕ))
