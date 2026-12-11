# Bézout matrix of two polynomials in a chosen basis

Let $P,Q\in K[t]$ over a field $K$ of characteristic zero, with maximum degree $n\geq1$. Choose an ordered basis $\Phi=(\phi_0,\ldots,\phi_{n-1})$ of the space of polynomials of degree less than $n$. The **Bézout matrix** $B_\Phi(P,Q)=(b_{ij})$ is the symmetric $n\times n$ coefficient matrix specified by

$$\frac{P(t)Q(x)-P(x)Q(t)}{t-x}=\sum_{i,j=0}^{n-1} b_{ij}\phi_i(t)\phi_j(x).$$

The expression on the left is the Cayley quotient, a polynomial of degree at most $n-1$ in each variable.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Module over a semiring](../../../../modules/module.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

None; this is a definition.

## Expansion

Local prerequisites still needed are field characteristic, coefficient matrices in a product basis, and division by the difference of the two variables.

## Related results

- [Sylvester matrix of two polynomials](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/sylvester-matrix-of-two-polynomials.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §1, basic notation, p. 2; §2, Definition 1 and equations (1)–(2), pp. 2–3.
