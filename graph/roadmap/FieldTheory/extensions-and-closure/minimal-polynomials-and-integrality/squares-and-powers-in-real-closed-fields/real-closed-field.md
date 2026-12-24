# Real closed field

A field $F$ is **real closed** when all three of the following conditions hold:

1. No finite sum of squares of elements of $F$ equals $-1$.
2. For every $a\in F$, at least one of $a$ and $-a$ is a square in $F$.
3. Every polynomial in $F[T]$ of odd degree has a root in $F$.

A square is an element $y^2$ with $y\in F$. The second condition is not an exclusive alternative: for $a=0$ both signs give the same square. No choice of order on $F$ is part of these conditions.

## Related results

- [When a field admits an order](../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/field-orderability.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Theorem 1.2.12, pp. 9–10, Definition 1.4.4, p. 13, and Proposition 1.4.8(a)–(b) and Definition 1.4.9, p. 14. The notes use the equivalent formulation in terms of a real field whose squares form an order.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRealClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L51 "IsRealClosed").
