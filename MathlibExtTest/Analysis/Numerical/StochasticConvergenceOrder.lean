/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StochasticConvergenceOrder
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory MathlibExt.Analysis.Numerical

-- The exact terminal value is zero; the coupled approximation has absolute error `1/N`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasStrongConvergenceOrder μ (fun _ ↦ 0) (fun N _ ↦ (N : ℝ)⁻¹) 1 := by
  refine ⟨zero_lt_one, aemeasurable_const, fun _ _ ↦ aemeasurable_const,
    1, zero_le_one, 1, Nat.zero_lt_one, ?_⟩
  intro N _
  refine ⟨integrable_const _, ?_⟩
  have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  simp [integral_const, probReal_univ, abs_of_nonneg hN, Real.rpow_neg_one]

-- The identity test has bias `1/N` between the point masses at `1/N` and zero.
example :
    HasWeakConvergenceOrder (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (fun N ↦ (Measure.dirac ((N : ℝ)⁻¹)).toProbabilityMeasure) {id} 1 := by
  refine ⟨zero_lt_one, ?_⟩
  intro g hg
  obtain rfl : g = id := Set.mem_singleton_iff.mp hg
  refine ⟨?_, 1, zero_le_one, 1, Nat.zero_lt_one, ?_⟩
  · change Integrable (id : ℝ → ℝ) (Measure.dirac 0)
    exact integrable_dirac (by simp)
  · intro N _
    change Integrable (id : ℝ → ℝ) (Measure.dirac ((N : ℝ)⁻¹)) ∧
      |(∫ x, id x ∂(Measure.dirac ((N : ℝ)⁻¹))) - (∫ x, id x ∂(Measure.dirac (0 : ℝ)))| ≤
        1 * (N : ℝ) ^ (-(1 : ℝ))
    refine ⟨integrable_dirac (by simp), ?_⟩
    have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    simp [integral_dirac, abs_of_nonneg hN, Real.rpow_neg_one]
