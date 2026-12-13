# Expected selection differential when selecting from a finite sample

Selecting the best $k$ of $N$ normal phenotypes gives an expected standardized selection differential that is the mean of the top $k$ normal order statistics; it is strictly below the infinite-population intensity and approaches it at rate $1/N$.

Let $X_1,\dots,X_N$ be independent $N(0,1)$ variables with order statistics $X_{(1)}\le\dots\le X_{(N)}$, let $1\le k<N$, $p=k/N$, let $x_p$ be the upper $p$-quantile of $N(0,1)$ and $\varphi$ its density, and put $i_p=\varphi(x_p)/p$.

**Theorem (Burrows, 1972).** Under the hypotheses above the expected selection differential of the $k$ selected individuals is

$$
i_N=\frac{1}{k}\sum_{j=N-k+1}^{N}\mathbb{E}\,X_{(j)}<i_p,\qquad i_N=i_p-\frac{1-p}{2p(N+1)\,i_p}+O(N^{-2})\quad(N\to\infty,\ p\ \text{fixed}).
$$

The strict inequality holds for every finite $N$; the deficit is largest when few individuals are selected from small samples.

## Depends on

None.

## Proof depends on

- [Truncation selection on a standard normal trait](../../lande-s-selection-gradient/integral-mul-indicator-ioi-div-eq-sqrt.md)
- [Order statistics of uniform variables have beta laws](../../../../Probability/distributions/continuous/has-law-order-statistic-beta-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Truncation selection intensity in an infinite population.
2. Expected order statistics of a normal sample and the finite-sample differential.
3. Asymptotic expansion of i_N and the inequality i_N < i_p.

## Sources

- [P. M. Burrows, *Expected selection differentials for directional selection*, Biometrics 28 (1972), 1091-1100](https://doi.org/10.2307/2528642)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
