# Center of a Lie algebra

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$. The *center* of $L$ is

$$
z(L) = \{ x \in L : [y, x] = 0 \text{ for all } y \in L \},
$$

regarded as an [ideal](../../lie-algebra-ideal.md) of $L$.

## Remarks

Milne treats the center over a field (Chapter I, §1, p. 15); the definition above applies over a commutative ring.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §1, “Derivations; the adjoint map”, p. 15 (over a field).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Abelian.lean#L282 "LieAlgebra.center"), in `Mathlib.Algebra.Lie.Abelian`, defined as [`LieModule.maxTrivSubmodule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Abelian.lean#L162 "LieModule.maxTrivSubmodule") of $L$ acting on itself.
