# Uniform polynomial convergence on the polynomial hull

Let $K\subseteq\mathbb C$ be compact, and let $P_n\in\mathbb C[X]$ for $n\ge 0$. Suppose the sequence converges uniformly on $K$. Then there is a function $g:\widehat K\to\mathbb C$ such that

$$
\lim_{n\to\infty}\sup_{z\in\widehat K}|P_n(z)-g(z)|=0.
$$

Here $\widehat K$ is the polynomial hull of $K$. The conclusion concerns the same sequence, with no values of the limit prescribed outside $K$. Suprema of absolute values are taken in $[0,\infty]$, with empty supremum zero.

## Depends on

- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial hull of a compact planar set](polynomial-hull.md)
- [Extended supremum norm on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Uniform convergence as convergence of the supremum errors](../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/tendsto-uniformly-on-iff-tendsto-sup-nor.md)

## Proof depends on

- [Evaluation of a polynomial difference](evaluation-of-a-polynomial-difference.md): the test polynomial is $P_m-P_n$.
- [A common upper bound bounds the indexed supremum](common-bound-for-an-indexed-supremum.md): use the bound from $K$ for the values indexed by $z\in\widehat K$.
- [Squeeze theorem for limits in an order topology](../../sequences-and-series/limits-of-real-sequences/squeeze.md): the two indices tend to infinity independently.
- [Uniform Cauchy criterion in the extended supremum norm](../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/uniform-cauchy-seq-on-iff-tendsto-sup-no.md)
- [Completeness of the complex scalars](../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/complex-completeness.md)
- [Existence of a uniform limit from supremum errors](../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/exists-uniform-limit-iff-tendsto-sup-nor.md): the complete target is $\mathbb C$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=215), version 1.10, 5 November 2026, §9.3, Definition 9.3.1, p. 214, for the hull and Proposition 9.3.4, p. 215, for uniform convergence. Exercise 9.3.1 on p. 215 suggests the uniform Cauchy criterion.
