/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyProcess

/-! # Tests for `MathlibExt.Probability.LevyProcess` -/

namespace MathlibExtTest.Probability.LevyProcess

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open scoped NNReal

/-- The zero process is a Lévy process for every complete, right-continuous filtration. -/
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous) :
    (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ∈ levyProcess P F hcomplete hright := by
  unfold levyProcess
  refine Set.mem_ofPred.mpr ⟨fun _ => measurable_const, fun _ => IsCadlag.const, ?_,
    fun s t _ => ?_, fun s t _ => ?_, fun τ hτ _ t => ⟨?_, ?_⟩⟩
  · simp
  · simpa using indep_bot_left (F s) (μ := P)
  · simp
  · simpa using indep_bot_left hτ.measurableSpace (μ := P)
  · simp

end MathlibExtTest.Probability.LevyProcess
