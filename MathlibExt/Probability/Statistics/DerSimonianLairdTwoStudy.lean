/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DerSimonianLaird

/-!
# Two-study moment estimator

For two study estimates with positive sampling variances, the untruncated DerSimonian–Laird
estimator is half the difference between the squared contrast and the sum of the two variances.
In particular the formula allows unequal sampling variances.

## References

* Rebecca DerSimonian and Nan Laird, *Meta-Analysis in Clinical Trials*, Controlled Clinical Trials
  7 (1986), 177–188, “Estimation and Computation” (pp. 182–183). The formula here is the two-study
  specialization of the untruncated expression inside the maximum on p. 183.
-/

public section

namespace WantedExt.Probability.Statistics.DerSimonianLairdWanted

open MathlibExt.Probability.Statistics.MetaAnalysis

/-- **Untruncated moment estimator for two studies.** If both sampling variances are positive,
subtract their sum from the squared difference of the two estimates and divide by two. -/
theorem momentEstimator_two (v y : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) :
    momentEstimator v y = ((y 0 - y 1) ^ 2 - (v 0 + v 1)) / 2 := by
  have h₀ := hv 0
  have h₁ := hv 1
  have hsum : 0 < v 0 + v 1 := add_pos h₀ h₁
  have hinv : 0 < (v 0)⁻¹ + (v 1)⁻¹ := add_pos (inv_pos.mpr h₀) (inv_pos.mpr h₁)
  have hQ : cochranQ v y = (y 0 - y 1) ^ 2 / (v 0 + v 1) := by
    rw [cochranQ_eq_sum_sq_sub hv (y 1)]
    simp only [Fin.sum_univ_two, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    field_simp [h₀.ne', h₁.ne', hsum.ne', hinv.ne']
    ring
  have hscale : weightScale v = 2 / (v 0 + v 1) := by
    rw [weightScale_eq_sum_mul_sub]
    simp only [Fin.sum_univ_two, add_sub_cancel_left, add_sub_cancel_right]
    field_simp [h₀.ne', h₁.ne', hsum.ne', hinv.ne']
    ring
  rw [momentEstimator, hQ, hscale]
  norm_num
  field_simp [hsum.ne']

end WantedExt.Probability.Statistics.DerSimonianLairdWanted
