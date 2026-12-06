/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.TruncatedGaussianCopula
public import MathlibExt.Probability.Statistics.KendallTau

@[expose] public section

namespace WantedExt.Biology.KendallTauTruncatedGaussianCopulaWanted

open MeasureTheory ProbabilityTheory ProbabilityTheory.TruncatedGaussianCopula Set

/-- **Kendall's tau bridge for the truncated Gaussian copula.** The raw law `P` has
strictly increasing coordinate transforms `f` with centered Gaussian covariance `S`,
positive semidefinite with unit diagonal, as specified by `IsCopulaLaw`. Observations
retain raw values strictly above the positive cutoffs `c` and `d`, and are zero otherwise.
The zero probabilities are `Φ(f j c)` and `Φ(f k d)`.

For an i.i.d. sample of size `n ≥ 2`, the expected sample tau-a is
`bridge (f j c) (f k d) (S j k)`. The existing degree-two `uStatistic kendallTauKernel`
equals twice the unordered-pair sign-product sum divided by `n(n-1)`; ties contribute
zero and remain in the denominator. The probability-law assumption and `n ≥ 2` make
this an expectation of the stated sample statistic.

The existing bridge is `-2 Φ₄(-a,-b,0,0; sigmaA r) + 2 Φ₄(-a,-b,0,0; sigmaB r)`,
with the source's four-dimensional correlation matrices. For every finite pair of
transformed cutoffs it is strictly increasing on `[-1,1]`, hence has a unique inverse
on its image, which is also the unique squared-error minimizer there. This applies
in particular to finite plug-in cutoffs returned by `thresholdEstimate`, the existing
inverse-normal estimate from the fraction of exact zeros. An inverse fit requires
the target tau to lie in the bridge's image.

Source: G. Yoon, I. Gaynanova and C. L. Müller, "Microbial Networks in SPRING -
Semi-parametric Rank-Based Correlation and Partial Correlation Estimation for
Quantitative Microbiome Data", Frontiers in Genetics 10:516 (2019), Section 2,
Definitions 1–2, Theorem 1 and Remark 1, https://doi.org/10.3389/fgene.2019.00516. -/
public theorem_wanted truncatedGaussianCopula_bridge {p n : ℕ}
    (P : Measure (Fin p → ℝ)) [IsProbabilityMeasure P]
    (f : Fin p → ℝ → ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (hcop : IsCopulaLaw P f S) (j k : Fin p) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hn : 2 ≤ n) :
    (P.real {u | observe c (u j) = 0} = cdf (gaussianReal 0 1) (f j c)) ∧
    (P.real {u | observe d (u k) = 0} = cdf (gaussianReal 0 1) (f k d)) ∧
    (kendallTau (observedLaw P j k c d) = bridge (f j c) (f k d) (S j k)) ∧
    ((∫ x : Fin n → ℝ × ℝ, uStatistic kendallTauKernel x
        ∂(Measure.pi fun _ => observedLaw P j k c d)) =
      bridge (f j c) (f k d) (S j k)) ∧
    ∀ a b : ℝ,
      StrictMonoOn (bridge a b) (Icc (-1 : ℝ) 1) ∧
      ∀ t ∈ bridge a b '' Icc (-1 : ℝ) 1,
        (∃! r, r ∈ Icc (-1 : ℝ) 1 ∧ bridge a b r = t) ∧
        (∃! r, r ∈ Icc (-1 : ℝ) 1 ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
          (bridge a b r - t) ^ 2 ≤ (bridge a b s - t) ^ 2)

end WantedExt.Biology.KendallTauTruncatedGaussianCopulaWanted
