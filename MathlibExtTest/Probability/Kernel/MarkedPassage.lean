/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Kernel.MarkedPassage

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- The mark may be identical to the time; no independent-mark hypothesis is available.
example (μ : Measure ℝ) [IsFiniteMeasure μ] (a : Set ℝ) (ha : MeasurableSet a) :
    μ a = ∫⁻ s in a, ∫⁻ z, condDistrib id (fun w : ℝ => (w, w)) μ (s, z) a
      ∂condDistrib id id μ s ∂μ := by
  simpa using measure_preimage_eq_setLIntegral_marked (μ := μ) (T := id) (Z := id) (Y := id)
    measurable_id measurable_id aemeasurable_id ha ha (Subset.rfl) (Filter.EventuallyEq.rfl)
