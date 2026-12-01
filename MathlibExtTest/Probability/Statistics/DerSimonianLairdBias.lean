/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.DerSimonianLairdBias
import MathlibExt.Probability.Statistics.DerSimonianLairdTwoStudy
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Regression tests for DerSimonian–Laird estimator bias

## References

* The finite sign-space enumeration follows `integral_signMeasure` in
  `MathlibExtTest.Probability.Statistics.DerSimonianLaird`.
-/

namespace MathlibExtTest.Probability.Statistics.DerSimonianLairdBias

open MeasureTheory MathlibExt.Probability.Statistics.MetaAnalysis
open WantedExt.Probability.Statistics.DerSimonianLairdWanted
open scoped ENNReal

private abbrev Outcomes := Fin 2 × Fin 2

private noncomputable def uniform : Measure Outcomes := (4 : ℝ≥0∞)⁻¹ • Measure.count

private def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def observations (ω : Outcomes) : Fin 2 → ℝ := ![sign ω.1, sign ω.2]

private theorem integral_uniform (f : Outcomes → ℝ) :
    (∫ ω, f ω ∂uniform) = (1 / 4 : ℝ) * ∑ ω, f ω := by
  rw [uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv]
  norm_num [smul_eq_mul, one_div]

-- With zero study effects and independent symmetric sign errors, the sampling variances are one.
-- The untruncated values are -1 on the two equal-sign outcomes and 1 on the other two.
example : (∫ ω, momentEstimator (fun _ => 1) (observations ω) ∂uniform) = 0 := by
  simp_rw [momentEstimator_two _ _ (fun _ => one_pos)]
  norm_num [integral_uniform, Fintype.sum_prod_type, Fin.sum_univ_two, observations, sign]

-- Truncation makes the two negative estimates zero and keeps the other two at one.
example : (∀ ω, 0 ≤ dlEstimator (fun _ => 1) (observations ω)) ∧
    (∫ ω, dlEstimator (fun _ => 1) (observations ω) ∂uniform) = 1 / 2 := by
  have hd (ω : Outcomes) := (equal_variances le_rfl 1 one_pos (observations ω) 0 le_rfl).1
  simp_rw [hd]
  refine ⟨fun _ => le_max_left _ _, ?_⟩
  norm_num [integral_uniform, Fintype.sum_prod_type, Fin.sum_univ_two, observations, sign, max_def]

-- Client: two studies with unit sampling variances and zero between-study variance.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (δ e : Fin 2 → Ω → ℝ) (hmodel : RandomEffectsModel μ δ e (fun _ => 1) 0) :
    (∫ ω, momentEstimator (fun _ => 1) (fun i => δ i ω + e i ω) ∂μ) = 0 ∧
      (∀ ω, 0 ≤ dlEstimator (fun _ => 1) (fun i => δ i ω + e i ω)) ∧
      0 ≤ ∫ ω, dlEstimator (fun _ => 1) (fun i => δ i ω + e i ω) ∂μ := by
  simpa only [zero_add] using
    momentEstimator_unbiased_dlEstimator_bias_of_randomEffectsModel μ le_rfl (fun _ => 1)
      (fun _ => one_pos) 0 0 le_rfl δ e hmodel

end MathlibExtTest.Probability.Statistics.DerSimonianLairdBias
