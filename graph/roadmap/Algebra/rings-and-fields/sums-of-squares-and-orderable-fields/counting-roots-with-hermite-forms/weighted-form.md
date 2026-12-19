# The Hermite form of a monic polynomial with a weight

Over a field $K$, take $f,g\in K[X]$ with $f$ monic of degree $d$. Let $C_f$ be the matrix of multiplication by $X$ on $K[X]/(f)$ in the power basis. Index the variables by $0,\ldots,d-1$. The Hermite form of $f$ with weight $g$ is the quadratic form

$$H(f,g)(T)=\sum_{0\le i,j<d}\operatorname{tr}\!\left(g(C_f)C_f^{\,i+j}\right)T_iT_j.$$

The unweighted form $H(f)$ means $H(f,1)$. If $K$ has characteristic different from two, the associated symmetric matrix has $(i,j)$ entry $\operatorname{tr}(g(C_f)C_f^{\,i+j})$. It is a Hankel matrix: the entry depends only on $i+j$. The definition of the quadratic polynomial itself does not require this characteristic restriction.

## Depends on

- [Field](../../field.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

In the assertion about the associated symmetric matrix, the two off-diagonal terms combine in the quadratic polynomial; division by two recovers the matrix entries.

## Expansion

Define the trace form and identify its associated matrix in characteristic different from two as in Schweighofer, Definition 1.6.2 and Remark 1.6.3, p. 26. No page yet states the trace of a square matrix or the companion matrix; a good expansion adds and links them.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Definition 1.6.2 and Remark 1.6.3, printed p. 26, with the companion convention in Reminder 1.6.1(i), pp. 24–25.
