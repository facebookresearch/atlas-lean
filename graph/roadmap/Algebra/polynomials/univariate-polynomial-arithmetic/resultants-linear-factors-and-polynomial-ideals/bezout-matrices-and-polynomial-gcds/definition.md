# Bézout matrix of two polynomials in a chosen basis

Let $P,Q\in K[t]$ over a field $K$ of characteristic zero, with maximum degree $n\geq1$. Choose an ordered basis $\Phi=(\phi_0,\ldots,\phi_{n-1})$ of the space of polynomials of degree less than $n$. The **Bézout matrix** $B_\Phi(P,Q)=(b_{ij})$ is the symmetric $n\times n$ coefficient matrix specified by

$$\frac{P(t)Q(x)-P(x)Q(t)}{t-x}=\sum_{i,j=0}^{n-1} b_{ij}\phi_i(t)\phi_j(x).$$

The expression on the left is the Cayley quotient, a polynomial of degree at most $n-1$ in each variable.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), here equal to zero.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md), over $K$ and over the coefficient ring $K[x]$.
- [Module over a semiring](../../../../modules/module.md)
- [Submodule](../../../../modules/submodule.md), for the $K$-subspace of $K[t]$ in which all coefficients of index at least $n$ vanish.
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md), for coordinates in the ordered basis $\Phi$.
- [A product basis for the tensor product of free modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md), for the coefficient array in the basis $\phi_i(t)\phi_j(x)$.

## Proof depends on

- [The factor theorem for a linear polynomial](../../factor-theorem.md), for divisibility by $t-x$ in $K[x][t]$.
- [Natural degree of a product](../../natural-degree-of-a-product/statement.md), for the degree bound in each variable when the numerator is nonzero.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §1, basic notation, p. 2; §2, Definition 1 and equations (1)–(2), pp. 2–3. The source is an unrefereed preprint.
