# Radical of a Lie algebra

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$. The *radical* of $L$, written $\operatorname{rad}(L)$, is the smallest [ideal](../lie-algebra-ideal.md) of $L$ containing every ideal of $L$ that is [solvable](../solvable-lie-algebra.md) as a Lie algebra with the restricted bracket: the supremum of the solvable ideals in the lattice of ideals of $L$. It contains every solvable ideal by definition. No finiteness is assumed, and the definition does not claim that $\operatorname{rad}(L)$ is itself solvable.

When $L$ is Noetherian as an $R$-module, for instance finite-dimensional over a field, $\operatorname{rad}(L)$ is solvable ([The radical is the largest solvable ideal](radical-is-solvable.md)), so it is the largest solvable ideal of $L$, which is how the source defines the radical.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Definition 3.6, p. 35, after Corollary 3.5.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.radical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L363 "LieAlgebra.radical"), in `Mathlib.Algebra.Lie.Solvable`.
