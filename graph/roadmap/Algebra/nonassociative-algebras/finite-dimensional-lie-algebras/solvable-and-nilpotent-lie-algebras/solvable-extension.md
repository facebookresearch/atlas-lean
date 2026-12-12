# An extension of a solvable Lie algebra by a solvable ideal is solvable

Let $R$ be a commutative ring, $L$ a [Lie algebra](lie-algebra.md) over $R$ and $I$ an [ideal](../../lie-algebra-ideal.md) of $L$. If $I$, as a Lie algebra with the restricted bracket, and the [quotient](quotient-lie-algebra.md) $L/I$ are both [solvable](solvable-lie-algebra.md), then $L$ is solvable. No finiteness is assumed.

## Remarks

Milne's Proposition 3.4(b) (Chapter I, p. 34) is the finite-dimensional case over a field.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Proposition 3.4(b), p. 34, for finite-dimensional Lie algebras over a field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.isSolvable_of_isSolvable_ideal_quotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L466 "LieAlgebra.isSolvable_of_isSolvable_ideal_quotient"), in `Mathlib.Algebra.Lie.Solvable`.
