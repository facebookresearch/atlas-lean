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

## Proof depends on

- [Changing polynomial basis gives a congruence of Bézout matrices](change-of-basis.md)
- [Rank of a product of matrices](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md)

## Expansion

The proof needs the monomial-basis rank formula of §4.1, polynomial gcd, and rank as the dimension of a column space. The paper refers to its reference [13] for the monomial-basis proof.

## Related results

- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4, block matrices and Theorem 2, p. 7, for the monomial basis; §4.2, first display and ensuing rank equality, p. 8, for an arbitrary common basis.
