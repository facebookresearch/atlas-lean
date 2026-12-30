# Recovering a simple common root from a Bézout null vector

Let $P,Q\in K[t]$ be nonzero and nonproportional, with $K$ a field of characteristic zero and $n=\max(\deg P,\deg Q)\geq2$. Suppose their monic gcd is $t-\alpha$. Fix an ordered basis $\Phi=(\phi_i)_{0\le i<n}$ of $K[t]_{<n}$ and write the constant and linear polynomials in it:

$$1=\sum_i a_i\phi_i(t),\qquad t=\sum_i b_i\phi_i(t).$$

For any nonzero column $u=(u_i)$ satisfying $B_\Phi(P,Q)u=0$, the denominator below is nonzero and the common root is

$$\alpha=\frac{\sum_i b_i u_i}{\sum_i a_i u_i}.$$

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Degree from the largest exponent](../../degree-from-the-largest-exponent/statement.md)
- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md), for the notion of a gcd of $P$ and $Q$
- [Monicity over a semiring](../../../reciprocal-0-1-polynomials/littlewood-divisors-with-newman-multiples/monic-over-a-semiring.md)
- [Associated monic polynomials are equal](../../associated-monic-polynomials-are-equal.md), for the uniqueness of the monic gcd
- [Root of a polynomial](../root-of-a-polynomial.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Linear map](../../../../modules/linear-map.md)
- [A row computes one coordinate of the action](../../../../../LinearAlgebra/matrix-algebra/the-matrix-action-on-module-valued-columns/a-row-computes-one-coordinate-of-the-action.md), for the product of a matrix and a column

## Proof depends on

- [Common roots and their multiplicities span the Bézout kernel](common-root-kernel.md)
- [Roots of a product of distinct monic linear factors](../../../../zeros-of-polynomials/taylor-expansion-and-double-roots/repeated-roots-of-new-polynomial-pell-factors/reduced-angles-and-simple-roots/linear-factor-roots.md), for the single factor $t-\alpha$
- [The factor theorem for a linear polynomial](../../factor-theorem.md)
- [Membership in the span of one vector](../../../../../LinearAlgebra/bases-and-dimension/linear-combinations-and-spans/membership-in-the-span-of-one-vector.md)
- [Evaluation at a point as a linear map on polynomials](../evaluation-at-a-point-as-a-linear-map.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §3.2, Proposition 1, equation (6) and proof, p. 6. The source is an unrefereed preprint.
