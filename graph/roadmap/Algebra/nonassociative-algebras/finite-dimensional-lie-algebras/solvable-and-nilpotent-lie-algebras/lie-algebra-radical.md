# Radical of a Lie algebra

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$. The *radical* of $L$, written $\operatorname{rad}(L)$, is the smallest [ideal](../../lie-algebra-ideal.md) of $L$ containing every ideal of $L$ that is [solvable](solvable-lie-algebra.md) as a Lie algebra with the restricted bracket: the supremum of the solvable ideals in the lattice of ideals of $L$. No finiteness is assumed.

## Remarks

For a finite-dimensional Lie algebra over a field, Milne defines the radical as the largest solvable ideal (Definition 3.6, following Corollary 3.5). The supremum in the definition above makes sense without a finiteness hypothesis.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §3, Definition 3.6, p. 35, after Corollary 3.5, for finite-dimensional Lie algebras over a field, where the radical is the largest solvable ideal.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra.radical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L363 "LieAlgebra.radical"), in `Mathlib.Algebra.Lie.Solvable`.
