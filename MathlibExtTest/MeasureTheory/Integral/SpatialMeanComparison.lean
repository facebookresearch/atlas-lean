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

example {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] (b : ℝ) :
    (∫ _ : X, b ∂ν) ^ 2 ≤ ∫ _ : X, b ^ 2 ∂ν := by
  simpa using quadratic_mean_le_integral_of_ae_le (ν := ν) (u := fun _ => b)
    (r := fun _ => b ^ 2) (A := 1) (B := 0) zero_le_one (integrable_const _)
    (integrable_const _) (integrable_const _) (.of_forall fun _ => by simp)

example {X ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {u : ι → X → ℝ} {l : Filter ι} (h : limsup (fun t => eLpNorm (u t) 1 ν) l = ⊤) :
    limsup (fun t => eLpNorm (u t) ⊤ ν) l = ⊤ := limsup_eLpNorm_eq_top_of_one le_top h
