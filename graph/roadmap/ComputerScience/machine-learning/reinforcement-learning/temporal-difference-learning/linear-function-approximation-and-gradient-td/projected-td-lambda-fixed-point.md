# Projected TD($\lambda$) fixed point and approximation error

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$ with unique stationary probability $\pi$ positive on every state. Use the TD($\lambda$) return operator with discount $0<\gamma<1$ and real costs $g(i,j)$ of finite second moment under $\pi(i)P_{ij}$. Write $D=\operatorname{diag}(\pi)$ and let $J^*$ be the expected discounted cost.

Take $K$ linearly independent real features in $L^2(S,D)$, with $K$ a positive integer. Let $\Phi$ have these features as columns, so $\Phi r$ is their linear combination with coefficients $r\in\mathbb R^K$. Write $\Pi$ for nearest-point projection onto their span in $\|\cdot\|_D$:

$$
\Pi=\Phi(\Phi^\top D\Phi)^{-1}\Phi^\top D.
$$

For each $\lambda\in[0,1]$, the map $\Pi T^{(\lambda)}$ on $L^2(S,D)$ is contracting with constant $\gamma(1-\lambda)/(1-\gamma\lambda)$. Its unique fixed point is $\Phi r^*$ for a unique $r^*\in\mathbb R^K$, and

$$
\|\Phi r^*-J^*\|_D\le
\frac{1-\lambda\gamma}{1-\gamma}\,\|\Pi J^*-J^*\|_D.
$$

At $\lambda=1$ the fixed point is $\Pi J^*$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Nearest-point projection onto a convex set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)
- [Contracting map](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)

## Proof depends on

- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md)
- [Contraction of the TD($\lambda$) return operator](td-lambda-return-contraction.md)
- [The discounted cost is the unique fixed point of the TD($\lambda$) return operator](td-lambda-return-fixed-point.md)
- [The convex projection is $1$-Lipschitz](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [Banach's fixed-point theorem: existence](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-A, p. 677, equation (1) (projection), Assumptions 1 and 2, p. 679 (chain, costs and features), and §V, Lemmas 4 and 6 with the paragraph before Lemma 6, pp. 681-682 (contraction constant, projected fixed point, error and endpoint).
