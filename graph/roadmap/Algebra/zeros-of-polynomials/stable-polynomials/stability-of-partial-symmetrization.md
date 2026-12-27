# Stability of partial symmetrization in any number of variables

Fix an integer $n\ge2$. Let $f\in\mathbb C[z_1,\ldots,z_n]$ have degree at most one in each variable, and put $H=\{w\in\mathbb C:\operatorname{Im}w>0\}$. Suppose $f(z)\ne0$ for every $z\in H^n$. If $\tau$ transposes two distinct indices of $[n]=\{1,\ldots,n\}$ and fixes the rest, then for every real $\theta\in[0,1]$ and every $z\in H^n$,

$$
\theta f(z)+(1-\theta)f(z_{\tau(1)},\ldots,z_{\tau(n)})\ne0.
$$

Equivalently, write $f(z)=\sum_{S\subseteq[n]}c_S\prod_{j\in S}z_j$ with the empty product equal to $1$. The polynomial on the left is the stable generating polynomial of the complex masses $\theta c_S+(1-\theta)c_{\tau(S)}$, with $\tau(S)=\{\tau(j):j\in S\}$. No positivity or normalization of the masses is assumed.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Generating polynomial of complex masses on subsets](generating-polynomial-of-complex-subset-masses.md)
- [Transposition](../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)
- [Averaging a polynomial with a transposition](averaging-a-polynomial-with-a-transposition.md)
- [Stable polynomials](is-stable.md)

## Proof depends on

- [A weighted swap preserves bivariate complex stability](complex-stability-under-a-weighted-swap.md)
- [Composition of regular functions](../../polynomials/polynomial-maps-between-affine-spaces/comp.md)

## Sources

- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/pdf/0707.2340v2), arXiv:0707.2340v2 (2008), §2.1, (1), p. 5, (3) and Remark 2.1, p. 6, Definition 2.9, p. 9, and §4.4, Theorem 4.20, p. 29, with its bivariate reduction and polynomial formula, p. 30. The [version record](https://arxiv.org/abs/0707.2340v2) identifies this as the final version for *J. Amer. Math. Soc.*
- Journal edition: [*Journal of the American Mathematical Society* **22** (2009), no. 2, 521–567](https://doi.org/10.1090/S0894-0347-08-00618-8) (not read; unverified).
