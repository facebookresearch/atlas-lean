/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MedianOfMeans

/-!
# Univariate median-of-means estimator

Set `m = ⌊n / k⌋`. Split the first `k * m` of the `n` observations into `k` consecutive
blocks of size `m`, discard the remaining `n - k * m`, and take the upper sample median of
the block means. No knowledge of the variance is needed.

* `blockMean`: the `j`-th block mean, the canonical sample mean over block `j`.
* `medianOfMeans`: the univariate median-of-means estimator.
-/

@[expose] public section

namespace MathlibExt.Probability.MedianOfMeans

/-- **Block mean.** The empirical mean of block `j : Fin k`: the canonical sample mean
`FiniteProbability.sampleMean` of the `m = ⌊n / k⌋` values `X (j * m + t)` for
`t : Fin m`, where `X 0, …, X (n - 1)` are the `n` observations (0-indexed). This is the
page's `X̄_j = (1 / m) ∑_{i ∈ B_j} X_i` with `B_j = {j * m + t : 0 ≤ t < m}` for
`0 ≤ j < k`; indices at or above `k * m` are never read, so the leftover `n - k * m`
samples are discarded. This helper has no positivity hypothesis: when `m = 0` its empty
sample mean is `0`. -/
noncomputable def blockMean (n k : ℕ) (X : ℕ → ℝ) (j : Fin k) : ℝ :=
  FiniteProbability.sampleMean
    (fun t : Fin (n / k) => X (j.val * (n / k) + t.val))

/-- **Univariate median-of-means estimator.** For `n ≥ 1` observations `X 0, …, X (n - 1)`
and `1 ≤ k ≤ n` blocks of size `m = ⌊n / k⌋ ≥ 1`, the estimator
`μ̂_MoM(X_0, …, X_(n-1); k) = med(X̄_0, …, X̄_(k-1))` is the sample median (`sampleMedian`,
i.e. `med(y_0, …, y_(k-1)) = inf{y_j : k < 2 * #{i : y_i ≤ y_j}}`) of the `k` block means,
computed with no knowledge of the variance. This is the equal consecutive-block variant of
Lugosi–Mendelson §2.1: it discards the suffix, permits block size one, and uses the upper
median when the number of blocks is even.

Sources: A. S. Nemirovski and D. B. Yudin, *Problem Complexity and Method Efficiency in
Optimization*, Wiley-Interscience (1983), Chapter 6; M. R. Jerrum, L. G. Valiant and
V. V. Vazirani, *Random generation of combinatorial structures from a uniform distribution*,
Theoretical Computer Science 43 (1986), 169–188, Lemma 6.1,
https://doi.org/10.1016/0304-3975(86)90174-X; G. Lugosi and S. Mendelson, *Mean estimation
and regression under heavy-tailed distributions: a survey*, Foundations of Computational
Mathematics 19(5) (2019), 1145–1190, Section 2.1,
https://doi.org/10.1007/s10208-019-09427-x. -/
public def_wanted medianOfMeans (n k : ℕ) (X : ℕ → ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : 1 ≤ n / k) :
    { μ : ℝ // μ = sampleMedian (fun j : Fin k => blockMean n k X j) }

end MathlibExt.Probability.MedianOfMeans
