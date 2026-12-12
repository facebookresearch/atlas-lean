# The monic gcd coefficients give a relation on a Bézout kernel basis

Let $P,Q_1,\ldots,Q_r\in K[t]$ over a field of characteristic zero, with $r\geq1$, $\deg P=n\geq1$ and $\deg Q_j\le n$. Write the monic gcd as $D(t)=t^k+d_1t^{k-1}+\cdots+d_k$, with $0\le k<n$. In the monomial basis $1,t,\ldots,t^{n-1}$, stack the matrices $B(P,Q_j)$ vertically. Let the columns of $N\in K^{n\times k}$ be any basis of the kernel of this stack. If $Z$ consists of the first $k+1$ rows of $N$, then

$$ (d_k,d_{k-1},\ldots,d_1,1)Z=0.$$

When $k=0$, the coefficient list before the final $1$ is empty and $Z$ has one row and no columns.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](stacked-rank.md)
- [Submodule](../../../../modules/submodule.md)
- [Linear map](../../../../modules/linear-map.md)

## Proof depends on

- [Recovering the monic gcd from trailing-column relations](gcd-from-columns.md)
- [The trailing monomial-basis columns span the stacked Bézout matrix](trailing-columns.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

The proof uses a basis of the null space constructed from the column relations, followed by an invertible change of kernel basis; a local statement page about that change is still needed.

## Related results

- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4.3, Proposition 2, equation (7) and its proof, pp. 9–10. The first $k+1$ rows must exist.
