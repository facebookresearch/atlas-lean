# Generating polynomial of complex masses on subsets

For a positive integer $n$ put $[n]=\{1,\ldots,n\}$. A complex measure on the subsets of $[n]$ is specified by masses $c_S\in\mathbb C$ for $S\subseteq[n]$. Its **generating polynomial** is

$$
g_c(z_1,\ldots,z_n)=\sum_{S\subseteq[n]}c_S\prod_{j\in S}z_j.
$$

The empty product is $1$. The masses need not be nonnegative or sum to one. In the reverse direction, for a multi-affine polynomial (degree at most one in each variable), the corresponding mass at $S$ is the coefficient of $\prod_{j\in S}z_j$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/pdf/0707.2340v2), arXiv:0707.2340v2 (2008), §2.1, pp. 4–5, formula (1), and Remark 2.1, p. 6, for the extension to complex measures. The [version record](https://arxiv.org/abs/0707.2340v2) identifies this as the final version for *J. Amer. Math. Soc.*
