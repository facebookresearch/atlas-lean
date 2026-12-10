# The radical is the largest solvable ideal

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$ that is Noetherian as an $R$-module: every $R$-submodule of $L$ is finitely generated. Then the [radical](lie-algebra-radical.md) $\operatorname{rad}(L)$, the smallest ideal of $L$ containing every [solvable](../solvable-lie-algebra.md) ideal, is itself solvable. As it contains every solvable ideal, it is the largest solvable ideal of $L$. The Noetherian condition is on $L$ as an $R$-module, not on $R$. A finite-dimensional Lie algebra over a field is Noetherian as a module, which gives the source's statement that every Lie algebra contains a largest solvable ideal.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Corollary 3.5, p. 35, for finite-dimensional Lie algebras over a field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.radicalIsSolvable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L367 "LieAlgebra.radicalIsSolvable"), in `Mathlib.Algebra.Lie.Solvable`.
