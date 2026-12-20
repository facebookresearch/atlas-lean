# Multiplicity under restriction to an affine line

Let $F$ be a field, $n\ge1$ an integer and $P\in F[X_1,\ldots,X_n]$. For $a,b\in F^n$ form the univariate polynomial $Q(T)=P(a+Tb)$. At every $t\in F$,

$$
\operatorname{mult}(Q,t)\ge\operatorname{mult}(P,a+tb).
$$

Both multiplicities use the least total degree after translation, with value $\infty$ for the zero polynomial. This includes $b=0$ and restrictions that vanish identically.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Order of vanishing at a point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md)

## Proof depends on

- Substitution in a formal polynomial: in the translate at $a+tb$, each increment $Z_i$ is replaced by $b_i U$, where $U$ is the increment at $t$. A monomial of total degree $k$ then contributes only to the coefficient of $U^k$.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), Proposition 9.5.4(2) and Corollary 9.5.5, p. 125, specialized to a field.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), Proposition 6 and Corollary 7 with their proofs, p. 8.
