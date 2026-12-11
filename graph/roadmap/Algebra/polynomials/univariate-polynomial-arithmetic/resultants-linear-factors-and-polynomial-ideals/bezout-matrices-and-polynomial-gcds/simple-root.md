# Recovering a simple common root from a Bézout null vector

Let $P,Q\in K[t]$ be nonzero and nonproportional, with $K$ a field of characteristic zero and $n=\max(\deg P,\deg Q)\geq2$. Suppose their monic gcd is $t-\alpha$. Fix an ordered basis $\Phi=(\phi_i)_{0\le i<n}$ of $K[t]_{<n}$ and write the constant and linear polynomials in it:

$$1=\sum_i a_i\phi_i(t),\qquad t=\sum_i b_i\phi_i(t).$$

For any nonzero column $u=(u_i)$ satisfying $B_\Phi(P,Q)u=0$, the denominator below is nonzero and the common root is

$$\alpha=\frac{\sum_i b_i u_i}{\sum_i a_i u_i}.$$

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Common roots and their multiplicities span the Bézout kernel](common-root-kernel.md)
- [Linear map](../../../../modules/linear-map.md)

## Proof depends on

- [Common roots and their multiplicities span the Bézout kernel](common-root-kernel.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

The missing prerequisites are polynomial gcd, evaluation of basis polynomials at a root, and the coordinate description of vectors in a one-dimensional kernel.

## Related results

- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §3.2, Proposition 1, equation (6) and proof, p. 6.
