# Center of a Lie algebra

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$. The *center* of $L$ is

$$
z(L) = \{ x \in L : [y, x] = 0 \text{ for all } y \in L \},
$$

regarded as an [ideal](../lie-algebra-ideal.md) of $L$: the set of elements of $L$ on which the bracket action of $L$ on itself is zero. The source writes it as $\{x \in L : [x, y] = 0 \text{ for all } y \in L\}$, the same set because the bracket is skew-symmetric. Taking $R$ to be a field gives the source's definition.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §1, "Derivations; the adjoint map", p. 15, where the centre is described as the kernel of the adjoint map.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Abelian.lean#L282 "LieAlgebra.center"), in `Mathlib.Algebra.Lie.Abelian`, defined as [`LieModule.maxTrivSubmodule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Abelian.lean#L162 "LieModule.maxTrivSubmodule") of $L$ acting on itself.
