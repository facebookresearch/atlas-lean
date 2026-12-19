# Averaging a polynomial with a transposition

Let $n\ge2$ be an integer, $[n]=\{1,\ldots,n\}$, and $\tau$ a permutation of $[n]$ swapping two distinct indices and fixing the others. For real $0\le\theta\le1$ and $f\in\mathbb C[z_1,\ldots,z_n]$ of degree at most one in each variable, define **partial symmetrization** by

$$
(T_{\tau,\theta}f)(z)=\theta f(z)+(1-\theta)f(z_{\tau(1)},\ldots,z_{\tau(n)}).
$$

In subset coordinates, for complex masses $c_S$ indexed by $S\subseteq[n]$, the corresponding operation assigns mass $\theta c_S+(1-\theta)c_{\tau(S)}$ at $S$, where $\tau(S)=\{\tau(j):j\in S\}$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Generating polynomial of complex masses on subsets](generating-polynomial-of-complex-subset-masses.md)
- [Transposition](../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)
- [Regular functions](../../polynomials/polynomial-maps-between-affine-spaces/regular-function.md)

## Sources

- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/pdf/0707.2340v2), arXiv:0707.2340v2 (2008), §2.1, (1), p. 5, (3) and Remark 2.1, p. 6, and §4.4, polynomial formula in the proof of Theorem 4.20, p. 30. The [version record](https://arxiv.org/abs/0707.2340v2) identifies this as the final version for *J. Amer. Math. Soc.*
