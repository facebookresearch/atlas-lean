# The rank of stacked Bézout matrices gives the degree of a polynomial gcd

Let $K$ be a field of characteristic zero, let $P\in K[t]$ have degree $n\geq1$, and let $Q_1,\ldots,Q_r\in K[t]$ have degree at most $n$, with $r\geq1$. Choose the same ordered basis $\Phi$ of $K[t]_{<n}$ in every block. Form an $rn\times n$ matrix $H_\Phi$ by placing $B_\Phi(P,Q_1),\ldots,B_\Phi(P,Q_r)$ one below another in this order. Then

$$\deg\gcd(P,Q_1,\ldots,Q_r)=n-\operatorname{rank}_K H_\Phi.$$

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Linear map](../../../../modules/linear-map.md)
- [Submodule](../../../../modules/submodule.md)
- [Rank of a matrix](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md), iterated with monic normalization over the coefficient field.

## Proof depends on

- [Bézout matrix of two polynomials in a chosen basis](definition.md): symmetry identifies the rows and columns of each monomial block.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md): compare coefficients of $x^j$ in the Cayley quotient modulo $P(t)$.
- [Power basis of a polynomial quotient over a field](../../power-basis-of-a-polynomial-quotient.md): identify coefficient vectors with classes in $K[t]/(P)$, including the zero vector for a zero block.
- [Writing the gcd of a finite family as a linear combination](../../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/gcd-of-a-finite-family.md): reduce the combination modulo $P$.
- [Putting each vector's coordinates in a column](../../../../../LinearAlgebra/matrix-algebra/the-coordinate-matrix-of-a-vector-family/putting-each-vector-s-coordinates-in-a-column.md): reversing the basis change gives the inverse matrix.
- [Dimension of an ideal in a polynomial quotient](dimension-of-an-ideal-in-a-polynomial-quotient.md): the sum has codimension equal to the degree of the common gcd.
- [Rank from the row span](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank-from-the-row-span.md): apply this to the vertical stack.
- [Matrix rank as the rank of the column span](rank-and-column-span.md): the columns span the image of the stacked map.
- [Changing polynomial basis gives a congruence of Bézout matrices](change-of-basis.md)
- [Rank of a product of matrices](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md)

## Expansion

Compare the monomial formula and the common basis convention with Díaz-Toca
and Fioravanti, §§4.1–4.2. Check that the same right change matrix acts on
every block, even when one of the blocks is zero. The paper points to its
reference [13] for the monomial proof.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4, block matrices and Theorem 2, p. 7, for the monomial basis; §4.2, first display and ensuing rank equality, p. 8, for an arbitrary common basis. The source is an unrefereed preprint.
