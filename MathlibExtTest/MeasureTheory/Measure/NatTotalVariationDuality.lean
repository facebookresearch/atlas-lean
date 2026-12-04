/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.NatTotalVariationDuality
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

open MeasureTheory
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

-- Disjoint point masses have full variation 2, not the half-distance 1.
example :
    sSup ((fun h : ℕ → ℝ => |∫ n, h n ∂Measure.dirac 0 - ∫ n, h n ∂Measure.dirac 1|) ''
      {h | ∀ n, |h n| ≤ 1}) = 2 := by
  rw [sSup_integral_eq_tvDist, tvDist_of_mutuallySingular]
  · norm_num [Measure.dirac_real_apply_of_mem (Set.mem_univ (0 : ℕ)),
      Measure.dirac_real_apply_of_mem (Set.mem_univ (1 : ℕ))]
  · exact ⟨{1}, MeasurableSet.singleton 1, by simp, by simp⟩

-- This admissible test attains the bound for those point masses.
example : ∃ h : ℕ → ℝ, (∀ n, |h n| ≤ 1) ∧
    |(∫ n, h n ∂Measure.dirac 0) - ∫ n, h n ∂Measure.dirac 1| = 2 := by
  refine ⟨fun n => if n = 0 then -1 else 1, ?_, ?_⟩
  · intro n
    change |(if n = 0 then (-1 : ℝ) else 1)| ≤ 1
    split <;> norm_num
  · simp only [integral_dirac]
    norm_num

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    sSup ((fun h : ℕ → ℝ => |∫ n, h n ∂μ - ∫ n, h n ∂μ|) ''
      {h | ∀ n, |h n| ≤ 1}) = 0 := by
  rw [sSup_integral_eq_tvDist, tvDist_self]
