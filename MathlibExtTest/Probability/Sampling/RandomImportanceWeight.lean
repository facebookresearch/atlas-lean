/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.RandomImportanceWeight
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped NNReal ENNReal

-- The auxiliary score is nonconstant; proposal zeros are allowed where the prior factor vanishes.
example (μ : Measure Bool) (p q : Bool → ℝ≥0) (hq : AEMeasurable q μ)
    (h₀ : ∀ x, q x = 0 → p x = 0) :
    (∫ x, (∫ ω : Bool, ((p x : ℝ) * (if ω then 2 else 1) / q x) * 5 ∂Measure.dirac true)
      ∂(μ.withDensity fun x ↦ (q x : ℝ≥0∞))) = ∫ x, ((p x : ℝ) * 2) * 5 ∂μ := by
  have h := integral_randomWeight_div_proposal μ (fun _ ↦ Measure.dirac true) p q
    (fun _ (ω : Bool) ↦ if ω then 2 else 1) (fun _ ↦ 5) hq (by
      apply Filter.Eventually.of_forall
      intro x hx
      simp [h₀ x hx])
  simpa using h
