/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Diffusion.RankOneLyapunov

open ProbabilityTheory MeasureTheory
open scoped NNReal

-- Zero drift and zero diffusion give a solution from every real initial value, not just zero.
example {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) :
    SolvesRankOneMartingaleProblem (fun _ => 0) (fun _ => 0) F μ x (fun _ _ => x) := by
  refine ⟨ae_of_all _ fun _ => rfl, ae_of_all _ fun _ => continuous_const,
    fun _ => stronglyMeasurable_const, ?_⟩
  intro r _ f _
  constructor
  · intro T
    exact ae_of_all _ fun ω => by simp [rankOneDiffusionGenerator]
  · simpa [rankOneDiffusionGenerator] using (martingale_const F μ (f x))
