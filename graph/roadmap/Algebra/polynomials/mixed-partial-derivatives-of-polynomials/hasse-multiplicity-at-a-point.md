# Multivariate Hasse derivative

Let $F$ be a field, $n\ge1$ an integer, and $P\in F[X_1,\ldots,X_n]$. For $\alpha\in\mathbb N^n$ put $|\alpha|=\sum_i\alpha_i$ and $Z^\alpha=\prod_i Z_i^{\alpha_i}$. Write $D^\alpha P$ for the polynomial in $F[X_1,\ldots,X_n]$ determined by the formal expansion in a second tuple of indeterminates $Z$

$$
P(X+Z)=\sum_{\alpha\in\mathbb N^n}(D^\alpha P)(X)Z^\alpha.
$$

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None; this is a definition.

## Related results

- [Hasse differentiation of order $k$](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), for the one-variable convention.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), equation (9.1) and the translated expansion immediately after it, p. 124.
- Manik Dhar, Zeev Dvir and Ben Lund, [*Simple Proofs for Furstenberg Sets Over Finite Fields*](https://arxiv.org/pdf/1909.03180v2), *Discrete Analysis* 2021:22, §2.2, Definition 7, p. 5.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), Definition 2 and (1), p. 6.
