# Donoho-Jin optimality of higher criticism

The higher-criticism statistic built from ordered p-values has null growth $\sqrt{2\log\log n}$ and detects sparse normal mixtures strictly above Ingster's boundary without knowing the sparsity or signal strength.

Let the sparse mixture model of Ingster hold: $X_i$ independent, $H_0:X_i\sim N(0,1)$, $H_1:X_i\sim(1-n^{-\beta})N(0,1)+n^{-\beta}N(\sqrt{2r\log n},1)$ with unknown $\beta\in(\tfrac12,1)$, $r\in(0,1)$; let $p_{(1)}\le\dots\le p_{(n)}$ be the ordered one-sided p-values $p_i=\bar\Phi(X_i)$, fix $\alpha_0\in(0,1)$, and define $HC^\ast=\max_{1\le i\le\alpha_0n}\sqrt n\,(i/n-p_{(i)})/\sqrt{p_{(i)}(1-p_{(i)})}$.

**Theorem (Donoho and Jin, 2004).** Under the hypotheses above, under $H_0$

$$
\frac{HC^\ast}{\sqrt{2\log\log n}}\xrightarrow{\ \mathbb{P}\ }1,
$$

and for every $\delta>0$ and every $(\beta,r)$ with $r>\rho^\ast(\beta)$, the test rejecting $H_0$ when $HC^\ast>\sqrt{2(1+\delta)\log\log n}$ has type I error plus type II error tending to $0$ as $n\to\infty$. The null limit follows from Jaeschke's extreme-value theorem for the normalized uniform empirical process applied to the ordered p-values, whose marginal laws are beta.

## Depends on

- [Ingster's detection boundary for sparse normal mixtures](ingster-detection-boundary.md)

## Proof depends on

- [Order statistics of uniform variables have beta laws](../../../../Probability/distributions/continuous/has-law-order-statistic-beta-measure.md)
- [Ingster's detection boundary for sparse normal mixtures](ingster-detection-boundary.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Higher-criticism statistic from ordered p-values.
2. Null behaviour via empirical-process asymptotics.
3. Power above the Ingster boundary.

## Sources

- [D. Donoho and J. Jin, *Higher criticism for detecting sparse heterogeneous mixtures*, Annals of Statistics 32 (2004), 962-994](https://doi.org/10.1214/009053604000000265)
