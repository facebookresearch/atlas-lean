/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.SpatialMeanComparison

/-! # Boundary cases for the spatial mean estimates -/

open MeasureTheory Filter
open scoped ENNReal

example {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {u : X → ℝ}
    (hu : Integrable u ν) (h₂ : Integrable (fun x => u x ^ 2) ν) :
    (∫ x, u x ∂ν) ^ 2 ≤ ∫ x, u x ^ 2 ∂ν := by
  simpa only [one_mul, zero_mul, sub_zero] using
    quadratic_mean_le_integral_of_ae_le (A := 1) (B := 0) zero_le_one hu h₂ h₂
      (.of_forall fun _ => by simp)

example {X ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {u : ι → X → ℝ} {l : Filter ι} (h : limsup (fun t => eLpNorm (u t) 1 ν) l = ⊤) :
    limsup (fun t => eLpNorm (u t) ⊤ ν) l = ⊤ := limsup_eLpNorm_eq_top_of_one le_top h
