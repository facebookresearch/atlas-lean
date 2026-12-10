/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25TvStudentNormalAsymptoticHolds

/-!
# Eventual lower bounds from the Student-normal asymptotic

The test corollary uses
[`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.tvStudentNormalAsymptotic_holds`](https://doi.org/10.1051/ps/2014014)
to obtain an eventual lower bound with half the limiting constant.

## Main results

* [`MathlibExtTest.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25TvStudentNormalAsymptoticHolds.eventually_half_constant_lower_bound`](https://aimpl.org/steinhd/1/):
  the distance is eventually greater than half the limiting constant divided by the parameter.

## References

* AimPL: Stein's method and applications in high-dimensional statistics, Section 1, Problem 1.25,
  https://aimpl.org/steinhd/1/.
* I. Pinelis, Exact bounds on the closeness between the Student and standard normal distributions,
  ESAIM: Probab. Stat. 19 (2015), 24-27 (full version arXiv:1101.3328),
  https://doi.org/10.1051/ps/2014014.
-/

public section

namespace MathlibExtTest.Probability
namespace StudentTNormalTotalVariationAIMProbabilityProblem25TvStudentNormalAsymptoticHolds

open Filter Topology
open MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted

private theorem eventually_lower_bound (c : ℝ) (hc : c < pinelisConstant) :
    ∀ᶠ r : ℝ in atTop, c / r < tvStudentNormal r := by
  have h := tvStudentNormalAsymptotic_holds
  change Tendsto (fun r : ℝ => r * tvStudentNormal r) atTop (𝓝 pinelisConstant) at h
  filter_upwards [h.eventually_const_lt hc, eventually_gt_atTop (0 : ℝ)] with r hcr hr
  exact (div_lt_iff₀ hr).2 (by simpa only [mul_comm] using hcr)

/--
[`MathlibExtTest.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25TvStudentNormalAsymptoticHolds.eventually_half_constant_lower_bound`](https://aimpl.org/steinhd/1/)
gives an eventual lower bound using half of Pinelis's limiting constant.
-/
public theorem eventually_half_constant_lower_bound :
    ∀ᶠ r : ℝ in atTop, pinelisConstant / (2 * r) < tvStudentNormal r := by
  have hp : 0 < pinelisConstant := by
    unfold pinelisConstant
    positivity
  filter_upwards [eventually_lower_bound (pinelisConstant / 2) (half_lt_self hp)] with r hr
  simpa only [div_div] using hr

end StudentTNormalTotalVariationAIMProbabilityProblem25TvStudentNormalAsymptoticHolds
end MathlibExtTest.Probability
