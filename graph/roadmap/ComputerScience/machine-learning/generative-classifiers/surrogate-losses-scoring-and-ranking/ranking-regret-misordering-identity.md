# Bipartite ranking regret as a weighted misordering probability

Let $(X,Y)$ have law $D$ on $\mathcal X\times\{-1,1\}$, with $\mathcal X$ a
measurable space and $p=\mathbb P(Y=1)\in(0,1)$. Let $\eta:\mathcal X\to[0,1]$
be a version of $x\mapsto\mathbb P(Y=1\mid X=x)$, and let $X'$ be independent
of $X$ with the same law. For every measurable score
$f:\mathcal X\to[-\infty,\infty]$,

$$
\operatorname{Reg}^{\mathrm{rank}}_D(f)
=\frac{1}{2p(1-p)}\,\mathbb E\Big[\,|\eta(X)-\eta(X')|\,
  \big(\mathbf 1\{f \text{ orders } X,X' \text{ strictly against } \eta\}
  +\tfrac12\mathbf 1\{f(X)=f(X')\}\big)\Big],
$$

where $f$ orders $X,X'$ strictly against $\eta$ when $f(X)<f(X')$ and
$\eta(X)>\eta(X')$, or $f(X)>f(X')$ and $\eta(X)<\eta(X')$. Pairs with
$\eta(X)=\eta(X')$ contribute zero.

## Depends on

- [Bipartite ranking regret](bipartite-ranking-regret.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md), identifying the positive label with `true`.
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Conditional probabilities of the two opposite label orders](conditional-label-orders.md)
- [The posterior probability minimizes bipartite ranking risk](posterior-ranking-risk.md)

## Sources

- S. Agarwal, [*Surrogate Regret Bounds for Bipartite Ranking via Strongly Proper Losses*](https://jmlr.org/papers/volume15/agarwal14b/agarwal14b.pdf), Journal of Machine Learning Research 15 (2014), §5, Theorem 11, p. 1663, which states the identity as the result of Clémençon, Lugosi and Vayatis (2008), adapted to ties and to the conditioning on $Y\ne Y'$.
