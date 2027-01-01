# Traces of a polynomial evaluated on a split companion matrix

Let $K$ be a field, let $f\in K[X]$ be monic of degree $d$, and let $C_f$ represent multiplication by $X$ on $K[X]/(f)$ in the basis $1,X,\ldots,X^{d-1}$. Suppose $f$ splits over $K$, with distinct roots $x_1,\ldots,x_s$ of multiplicities $a_1,\ldots,a_s$. For $g\in K[X]$,

$$\operatorname{tr}(g(C_f))=\sum_{j=1}^s a_jg(x_j).$$

Here each integer $a_j$ acts in $K$. The trace accounts for root multiplicities; the companion matrix need not be diagonalizable.

## Depends on

- [Field](../../field.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

The characteristic polynomial of the companion matrix is $f$; after triangularization in the split case its diagonal lists the roots with their repetitions, and the trace is the sum of the diagonal entries.

## Expansion

Formalize the triangular companion-matrix trace computation in Schweighofer, Reminder 1.6.1(i), pp. 24–25.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Reminder 1.6.1(i), printed pp. 24–25.
