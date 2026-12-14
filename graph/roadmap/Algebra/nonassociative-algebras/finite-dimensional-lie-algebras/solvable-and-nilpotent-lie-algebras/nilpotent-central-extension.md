# A central extension of a nilpotent Lie algebra is nilpotent

Let $R$ be a commutative ring, $L$ a [Lie algebra](lie-algebra.md) over $R$ and $I$ an [ideal](../../lie-algebra-ideal.md) of $L$ contained in the [center](lie-algebra-center.md) $z(L)$. If the [quotient](quotient-lie-algebra.md) $L/I$ is [nilpotent](nilpotent-lie-algebra.md), then $L$ is nilpotent. No finiteness is assumed.

## Remarks

Milne's Proposition 2.5(b) (Chapter I, p. 28) is the finite-dimensional case over a field.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, Proposition 2.5(b), p. 28, for finite-dimensional Lie algebras over a field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.nilpotent_of_nilpotent_quotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L801 "LieAlgebra.nilpotent_of_nilpotent_quotient"), in `Mathlib.Algebra.Lie.Nilpotent`.
