# Simes' inequality and global test

For $n\ge1$ independent uniform p-values under the global null, the probability that no ordered p-value falls at or below its Simes threshold is exactly one minus alpha, so the Simes test has exact size alpha and rejects whenever Bonferroni does.

Let $n\ge1$ and let $p_1,\dots,p_n$ be independent and uniformly distributed on $[0,1]$, with order statistics $p_{(1)}\le\dots\le p_{(n)}$, and let $\alpha\in(0,1)$.

**Theorem (Simes, 1986).** Under the hypotheses above

$$
\Pr\Bigl(p_{(i)}>\frac{i\alpha}{n}\ \text{for all}\ i=1,\dots,n\Bigr)=1-\alpha.
$$

Hence rejecting the global null when $p_{(i)}\le i\alpha/n$ for some $i$ is an exact level-$\alpha$ test that rejects whenever Bonferroni does.

## Depends on

None.

## Proof depends on

- [Order statistics of uniform variables have beta laws](../../../../Probability/distributions/continuous/has-law-order-statistic-beta-measure.md)
- [Distribution function of an order statistic](../../../../Probability/distributions/continuous/measure-real-order-statistic-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ordered uniform p-values.
2. Exact computation of the Simes probability.
3. The Simes global test and comparison with Bonferroni.

## Sources

- [R. J. Simes, *An improved Bonferroni procedure for multiple tests of significance*, Biometrika 73 (1986), 751-754](https://doi.org/10.1093/biomet/73.3.751)
