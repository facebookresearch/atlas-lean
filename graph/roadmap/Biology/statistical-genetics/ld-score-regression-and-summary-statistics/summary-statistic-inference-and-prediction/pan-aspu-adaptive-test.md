# Adaptive sum of powered score tests (aSPU)

Sum-of-powered-score statistics interpolate between burden and variance-component tests and approach the maximum test; taking the minimum p-value over powers gives an adaptive test valid under resampling.

Let $U=(U_1,\dots,U_k)$ be the score vector for $k$ variants under a generalized linear null model, and for integers $\gamma\ge1$ define $\mathrm{SPU}(\gamma)=\sum_jU_j^\gamma$ and $\mathrm{SPU}(\infty)=\max_j|U_j|$.

**Theorem (Pan, Kim, Zhang, Shen and Wei, 2014).** Under the hypotheses above, $\mathrm{SPU}(1)$ is the burden score statistic, $\mathrm{SPU}(2)$ the sum-of-squared-score (variance-component) statistic, and

$$
\lim_{\gamma\to\infty}\bigl|\mathrm{SPU}(\gamma)\bigr|^{1/\gamma}=\max_j|U_j|\quad(\gamma\ \text{even});\qquad \mathrm{aSPU}=\min_{\gamma\in\Gamma}p_{\mathrm{SPU}(\gamma)},
$$

and the aSPU test calibrated by permutation or parametric bootstrap of the score vector controls type I error exactly in the resampling distribution.

## Depends on

None.

## Proof depends on

- [SKAT variance-component score statistic](../../association-tests/skat-variance-component-test/skat-q.md)
- [Permutation threshold for the maximum statistic of a genome scan](../../multiple-testing/permutation-thresholds-for-genome-scans/permutation-maximum-threshold.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Score statistics for multiple variants.
2. SPU family and its limits.
3. Adaptive minimum-p combination and its null calibration.

## Sources

- [W. Pan, J. Kim, Y. Zhang, X. Shen and P. Wei, *A powerful and adaptive association test for rare variants*, Genetics 197 (2014), 1081-1095](https://doi.org/10.1534/genetics.114.165035)
