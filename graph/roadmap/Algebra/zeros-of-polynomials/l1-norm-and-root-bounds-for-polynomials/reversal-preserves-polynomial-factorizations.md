# Reversal preserves polynomial factorizations

**Lemma (Abbott, “The Reversal Trick,” p. 5).** For a nonzero complex polynomial $p(X)=\sum_{j=0}^{n}c_jX^j$ of degree $n$, write $p^{\mathrm{rev}}(X)=\sum_{j=0}^{n}c_{n-j}X^j$ for its reversal. If $f,g,h\in\mathbb C[X]$ satisfy $f=gh$ and $f(0)\ne0$, then

$$
f^{\mathrm{rev}}=g^{\mathrm{rev}}h^{\mathrm{rev}}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$.
- [Reciprocal polynomial](../../polynomials/reciprocal-0-1-polynomials/is-reciprocal-poly.md), for coefficient reversal over $\mathbb Z$; the same operation is used here over $\mathbb C$.

## Sources

- John Abbott, [*Bounds on factors in $\mathbb Z[x]$*](https://doi.org/10.1016/j.jsc.2012.09.004), *Journal of Symbolic Computation* **50** (2013), 532–563. [arXiv:0904.3057v1](https://arxiv.org/pdf/0904.3057v1), §2, p. 3, definition of reversal, and “The Reversal Trick,” p. 5, multiplicativity of reversal.
