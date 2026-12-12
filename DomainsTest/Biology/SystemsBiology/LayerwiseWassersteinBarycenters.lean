/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LayerwiseWassersteinBarycenters

open MeasureTheory Set RootSystemMeasure

-- Atoms in the *horizontal* position are permitted: the test fixes that position to zero.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨ν.prod (Measure.dirac 0), inferInstance⟩
    (depthRescale μ).fst = volume.restrict (Icc (0 : ℝ) 1) := by
  dsimp only
  let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨ν.prod (Measure.dirac 0), inferInstance⟩
  have hm : (μ : Measure (ℝ × ℝ)).fst = ν := by simp [μ]
  have : NullSingletonClass (μ : Measure (ℝ × ℝ)).fst := by rw [hm]; infer_instance
  obtain ⟨κ, hκ, hk⟩ := exists_horizontalLayers μ
  simpa using (congrArg Measure.fst hk).symm
