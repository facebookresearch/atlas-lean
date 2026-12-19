/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.WangTransform
public import MathlibExt.Probability.Distributions.LogNormal
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Wang transforms of Gaussian and lognormal distribution functions

The asset CDF is the first component of the triple returned by `wangTransform`.

## References

* [S. S. Wang, *A Universal Framework for Pricing Financial and Insurance Risks*
  (p. 216, equation (1) and the two distribution examples)][wang2002universal].
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathlibExt.Economics.WangTransformWanted

/-- For any real `μ` and `lam` and positive standard deviation `σ`, the Wang transform with
parameter `lam` sends the CDF of `N(μ, σ²)` to that of `N(μ - lam * σ, σ²)`. It also sends
the CDF of the exponential of the first Gaussian to the CDF of the exponential of the second.
Thus in the lognormal case the shift applies to the mean of the logarithm.

Source: [S. S. Wang, *A Universal Framework for Pricing Financial and Insurance Risks*
(p. 216, equation (1) and the two distribution examples)][wang2002universal]. -/
public lemma wangTransform_gaussianReal_and_logNormalMeasure (μ lam : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) :
    (wangTransform (cdf (gaussianReal μ (σ ^ 2)))
      ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩ lam).1.1 =
        cdf (gaussianReal (μ - lam * σ) (σ ^ 2)) ∧
    (wangTransform (cdf (logNormalMeasure μ (σ ^ 2)))
      ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩ lam).1.1 =
        cdf (logNormalMeasure (μ - lam * σ) (σ ^ 2)) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have score (m x : ℝ) : BerryEsseenModel.normalCDF ((x - m) / σ) =
      cdf (gaussianReal m (σ ^ 2)) x := by
    rw [cdf_gaussianReal_eq_std m x hv, NNReal.coe_pow, Real.sqrt_sq σ.coe_nonneg]
    rfl
  have shift (x : ℝ) : cdf (gaussianReal (μ - lam * σ) (σ ^ 2)) x =
      BerryEsseenModel.normalCDF ((x - μ) / σ + lam) := by
    rw [← score, sub_sub_eq_add_sub, add_sub_right_comm, add_div, mul_div_cancel_right₀ _ hs]
  constructor
  · ext x
    rw [shift]
    obtain ⟨-, -, -, hscore, -⟩ := (wangTransform (cdf (gaussianReal μ (σ ^ 2)))
      ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩ lam).2
    exact hscore x _ (score μ x)
  · ext x
    let F := cdf (logNormalMeasure μ (σ ^ 2))
    have hF : IsDistributionFunction F := ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
    obtain ⟨-, hzero, -, hscore, -⟩ := (wangTransform F hF lam).2
    rcases le_or_gt x 0 with hx | hx
    · have zero (m : ℝ) : cdf (logNormalMeasure m (σ ^ 2)) x = 0 := by
        rw [cdf_eq_real, measureReal_def, measure_mono_null (Iic_subset_Iic.mpr hx)
          (logNormalMeasure_Iic_zero m (σ ^ 2)), ENNReal.toReal_zero]
      rw [zero (μ - lam * σ)]
      exact hzero x (zero μ)
    · have at_log (m : ℝ) : cdf (logNormalMeasure m (σ ^ 2)) x =
          cdf (gaussianReal m (σ ^ 2)) (Real.log x) := by
        rw [cdf_eq_real, logNormalMeasure_real_Iic _ _ hx, cdf_eq_real]
      rw [at_log (μ - lam * σ), shift]
      exact hscore x _ ((score μ _).trans (at_log μ).symm)

end MathlibExt.Economics.WangTransformWanted
