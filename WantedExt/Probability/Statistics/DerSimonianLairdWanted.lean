/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The DerSimonian–Laird random-effects estimator

In the random-effects model of meta-analysis, study `i` of `k ≥ 2` reports
`y_i = μ + δ_i + e_i`, where the study effect `δ_i` has mean `0` and variance `Δ²` (the
between-study variance), the sampling error `e_i` has mean `0` and known variance `v_i > 0`, and
all `2k` deviations are pairwise uncorrelated and square integrable. With the fixed-effect weights
`w_i = 1 / v_i`, Cochran's statistic `Q` (`MetaAnalysis.cochranQ v y`) has expectation
`E Q = (k - 1) + Δ² (S₁ - S₂ / S₁)`, where `S_r = ∑ w_i^r`. Equating `Q` with its expectation
gives DerSimonian and Laird's moment estimator `Δ̂² = max {0, (Q - (k - 1)) / (S₁ - S₂ / S₁)}`.
The pooled estimate weights study `i` in proportion to `(v_i + Δ²)⁻¹`, that is, it uses the
inverse-variance weights `MetaAnalysis.inverseVarianceWeights` of the total variances
`v_i + Δ²`; its variance is `(∑ (v_i + Δ²)⁻¹)⁻¹`.

Cochran's statistic and the inverse-variance weights are those of
`MathlibExt.Probability.Statistics.CochranQ` and `MathlibExt.Probability.Statistics.MetaAnalysis`,
where the minimum-variance property of the weights is proved for independent estimates. Here the
deviations are only assumed uncorrelated, as in the source.

Sources: R. DerSimonian and N. Laird, "Meta-analysis in clinical trials", Control. Clin. Trials 7
(1986) 177–188, pp. 181–183, equations (2)–(4).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.Probability.Statistics.CochranQ
public import MathlibExt.Probability.Statistics.DerSimonianLairdBias
