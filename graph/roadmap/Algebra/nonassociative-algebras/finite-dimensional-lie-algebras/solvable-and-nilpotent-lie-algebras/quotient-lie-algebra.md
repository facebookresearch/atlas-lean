# Quotient of a Lie algebra by an ideal

Let $R$ be a commutative ring, $L$ a [Lie algebra](lie-algebra.md) over $R$ and $I$ an [ideal](../../lie-algebra-ideal.md) of $L$. The quotient $R$-module $L/I$ is a Lie algebra over $R$ with the bracket

$$
[x + I, y + I] = [x, y] + I, \qquad x, y \in L.
$$

Here $x + I$ is the class of $x$ in $L/I$, and the $R$-module structure of $L/I$ is the quotient one. No finiteness is assumed.

## Remarks

Taking $R$ to be a field gives Milne's quotient (Chapter I, §1, p. 15).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §1, "The isomorphism theorems", p. 15.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieSubmodule.Quotient.lieQuotientLieAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Quotient.lean#L161 "LieSubmodule.Quotient.lieQuotientLieAlgebra"), in `Mathlib.Algebra.Lie.Quotient`, with the bracket [`LieSubmodule.Quotient.lieQuotientHasBracket`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Quotient.lean#L113 "LieSubmodule.Quotient.lieQuotientHasBracket").
