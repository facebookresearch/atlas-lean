/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpUpper

/-!
# Tests for the Davis–Power upper bound

The upper bound bounds the comparison constant above by `c0 ^ 2`, forces `c0 ≠ 0` and
`c0 ^ 2 ≥ 1`, and dominates a standard Gaussian by `|c0| G` in the convex order.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConvexSubGaussianComparison
open MathlibExt.Probability.ConvexSubGaussianComparisonWanted
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerSharpUpper

-- The theorem, as stated.
example : IsAdmissibleConstant (ENNReal.ofReal (davisPowerC0 ^ 2)) :=
  davisPowerSharpUpper

-- The comparison constant is at most `c0 ^ 2`.
example : comparisonConstant ≤ ENNReal.ofReal (davisPowerC0 ^ 2) :=
  comparisonConstant_le_of_isAdmissibleConstant davisPowerSharpUpper

-- Admissibility includes `0 < c0 ^ 2`, so `c0 ≠ 0`.
example : davisPowerC0 ≠ 0 := by
  have h := ENNReal.ofReal_pos.mp davisPowerSharpUpper.2.1
  intro h0
  simp [h0] at h

-- Every admissible variance factor is at least `1`, so `c0 ^ 2 ≥ 1`.
example : 1 ≤ davisPowerC0 ^ 2 :=
  ENNReal.one_le_ofReal.mp (one_le_of_isAdmissibleConstant davisPowerSharpUpper)

/-- The standard Gaussian has a 1-sub-Gaussian tail. -/
private theorem standardGaussian_tail :
    IsOneSubGaussianTail (gaussianReal 0 1) (fun x : ℝ => x) := by
  have hmgf : HasSubgaussianMGF (fun x : ℝ => x) 1 (gaussianReal 0 1) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    simp [mgf_fun_id_gaussianReal]
  exact IsOneSubGaussianTail.of_hasSubgaussianMGF measurable_id hmgf (by simp)

-- A nondegenerate instance: the standard Gaussian is convexly dominated by `|c0| G`.
example : ConvexDominated (gaussianReal 0 1) (fun x : ℝ => x) (gaussianReal 0 1)
    (fun g : ℝ => |davisPowerC0| * g) := by
  have h := davisPowerSharpUpper.elim (gaussianReal 0 1) (fun x : ℝ => x) standardGaussian_tail
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs] at h

end MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerSharpUpper
