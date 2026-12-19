/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonuniformAbsoluteMomentTransfer
import Mathlib.Tactic

open MathlibExt.Complexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Tail-error bound at the positive error `e = 1/10`, on two arbitrary measures. -/
example {μ ν : Measure ℝ} (hi : Integrable id μ) (hj : Integrable id ν)
    (err : ∀ t > 0, |μ.real {x | t < |id x|} - ν.real {y | t < |id y|}| ≤ (1 / 10) / (1 + t ^ 3)) :
    |(∫ x, |x| ∂μ) - ∫ y, |y| ∂ν| ≤ 3 / 20 := by
  have h := nonuniform_absolute_moment_transfer hi hj (by norm_num) err
  norm_num at h ⊢; linarith

/-- CDF-error bound at the positive error `e = 1/10`. -/
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Integrable id μ) (hn : Integrable id ν)
    (herr : ∀ t : ℝ, |cdf μ t - cdf ν t| ≤ (1 / 10) / (1 + |t| ^ 3)) :
    |(∫ x, |x| ∂μ) - ∫ x, |x| ∂ν| ≤ 3 / 10 := by
  have h := cubic_cdf_absolute_moment_gap μ ν hm hn (by norm_num) herr
  norm_num at h ⊢; linarith

/-- Equal masses at `-1` and `1`. -/
private noncomputable def atoms : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure atoms :=
  ⟨by simp [atoms, ENNReal.inv_two_add_inv_two]⟩

/-- At `t = 1` the strict absolute tail is `0`, and so is its expression through the open left
ray and the cdf; closing either ray counts an atom of mass `1/2`. -/
example : atoms.real {x | 1 < |x|} = 0 ∧ atoms.real (Iio (-1)) + (1 - cdf atoms 1) = 0 ∧
    atoms.real (Iic (-1)) = 1 / 2 ∧ atoms.real (Ici 1) = 1 / 2 := by
  have hc : cdf atoms 1 = 1 := by
    rw [cdf_eq_real]; simp [atoms, measureReal_def, ENNReal.inv_two_add_inv_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [atoms, measureReal_def]
  · rw [hc]; simp [atoms, measureReal_def]
  all_goals norm_num [atoms, measureReal_def, ENNReal.toReal_inv]
