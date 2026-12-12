# Roeder-Wasserman optimal p-value weights for genome-wide tests

For one-sided normal tests with positive anticipated effects, the weights maximizing average power under a weighted Bonferroni budget have an explicit closed form, and any weights averaging one keep the familywise error rate at most alpha.

Let $m$ one-sided tests have $T_i\sim N(\xi_i,1)$ with anticipated effects $\xi_i>0$ (hypotheses without a positive anticipated effect are excluded from the optimization), let $\alpha\in(0,1)$, let prespecified weights $w_i\ge0$, chosen independently of the data, satisfy $\frac1m\sum_iw_i=1$, and reject $H_i$ when $p_i\le\alpha w_i/m$, with $\bar\Phi$ the standard normal upper tail and null p-values super-uniform.

**Theorem (Roeder and Wasserman, 2009).** Under the hypotheses above the average power $\frac1m\sum_i\bar\Phi(\bar\Phi^{-1}(\alpha w_i/m)-\xi_i)$ is concave in $w$ and is maximized by

$$
w_i=\frac{m}{\alpha}\,\bar\Phi\Bigl(\frac{\xi_i}{2}+\frac{c}{\xi_i}\Bigr),
$$

with $c\in\mathbb{R}$ chosen so that the weights average to one. Separately, by the union bound the familywise error rate is at most $\alpha$ for every prespecified choice of nonnegative weights averaging to one; data-dependent weights are not covered.

## Depends on

None.

## Proof depends on

- [Weighted Bonferroni procedure](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/multiple-testing-and-false-discovery-rate/weighted-bonferroni-procedure.md)
- [The Bonferroni procedure controls the FWER](../../../../Probability/hypothesis-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weighted Bonferroni power optimization.
2. Explicit optimal weights for normal tests.
3. Robustness of power to misspecified weights.

## Sources

- [K. Roeder and L. Wasserman, *Genome-wide significance levels and weighted hypothesis testing*, Statistical Science 24 (2009), 398-413](https://doi.org/10.1214/09-STS289)
