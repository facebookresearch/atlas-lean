# Zhong-Prentice bias-reduced estimation under the winner's curse

Effect estimates reported only when significant follow a truncated normal law and are biased away from zero; the conditional likelihood given selection yields bias-reduced estimators and corrected confidence intervals.

Let $\hat\beta\sim N(\beta,\sigma^2)$ with known $\sigma>0$, and let the estimate be reported only if $|\hat\beta|/\sigma>c$ for a threshold $c>0$.

**Theorem (Zhong and Prentice, 2008).** Under the hypotheses above the conditional density of $\hat\beta$ given selection is

$$
f(\hat\beta\mid\beta)=\frac{\sigma^{-1}\varphi\bigl((\hat\beta-\beta)/\sigma\bigr)}{\Phi(\beta/\sigma-c)+\Phi(-\beta/\sigma-c)}\,\mathbb{1}\{|\hat\beta|>c\sigma\},
$$

its maximizer is the conditional MLE, and the naive estimate overstates $|\beta|$ with bias that is largest near the threshold; averaging the naive and conditional estimators by their mean squared errors reduces bias.

## Depends on

None.

## Proof depends on

- [Sampling law of marginal effect estimates in a linkage-disequilibrium region](../../genomic-prediction-from-summary-statistics/sampling-law-of-regional-marginal-effect-estimates.md)
- [Fixed-effects meta-analysis as a likelihood-ratio test](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Selection on significance and truncated normal likelihood.
2. Conditional MLE and its bias.
3. Combined estimator and corrected intervals.

## Sources

- [H. Zhong and R. L. Prentice, *Bias-reduced estimators and confidence intervals for odds ratios in genome-wide association studies*, Biostatistics 9 (2008), 621-634](https://doi.org/10.1093/biostatistics/kxn001)
