/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.RandomImportanceWeight
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped NNReal ENNReal

-- A nonconstant auxiliary score; at a zero proposal density the mean numerator is zero.
example (μ : Measure Bool) (hq : AEMeasurable (fun x : Bool ↦ if x then (2 : ℝ≥0) else 0) μ) :
    (∫ x, (∫ ω : Bool, ((if x then (3 : ℝ) else 0) * (if ω then 2 else 1) /
      (if x then 2 else 0)) * 5 ∂Measure.dirac true)
      ∂(μ.withDensity fun x ↦ if x then (2 : ℝ≥0∞) else 0)) =
      ∫ x, ((if x then (3 : ℝ) else 0) * 2) * 5 ∂μ := by
  have h := integral_randomWeight_div_proposal μ (fun _ ↦ Measure.dirac true)
    (fun x ↦ if x then 3 else 0) (fun x ↦ if x then 2 else 0)
    (fun _ (ω : Bool) ↦ if ω then 2 else 1) (fun _ ↦ 5) hq (by
      apply Filter.Eventually.of_forall
      intro x
      cases x <;> simp)
  simpa [apply_ite] using h
