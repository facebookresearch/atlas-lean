# A Lie algebra that embeds in a solvable Lie algebra is solvable

Let $R$ be a commutative ring and let $L$ and $L'$ be [Lie algebras](lie-algebra.md) over $R$. If $L$ is [solvable](../solvable-lie-algebra.md) and $f \colon L' \to L$ is an injective homomorphism of Lie algebras, that is, an injective $R$-linear map with $f([x, y]) = [f(x), f(y)]$ for all $x, y \in L'$, then $L'$ is solvable. No finiteness is assumed. Applied to the inclusion of a [Lie subalgebra](lie-subalgebra.md) of a Lie algebra over a field, this gives the source's statement that subalgebras of solvable Lie algebras are solvable.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Proposition 3.4(a), p. 34, for finite-dimensional Lie algebras over a field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Function.Injective.lieAlgebra_isSolvable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L319 "Function.Injective.lieAlgebra_isSolvable"), in `Mathlib.Algebra.Lie.Solvable`.
