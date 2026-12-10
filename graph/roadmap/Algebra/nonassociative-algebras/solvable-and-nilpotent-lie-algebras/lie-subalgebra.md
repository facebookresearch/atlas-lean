# Lie subalgebra

Let $R$ be a commutative ring and $L$ a [Lie algebra](lie-algebra.md) over $R$. A *Lie subalgebra* of $L$ is an $R$-submodule $H \subseteq L$ such that $[x, y] \in H$ for all $x, y \in H$. With the restricted bracket, $H$ is a Lie algebra over $R$. Taking $R$ to be a field $k$, the $k$-submodules of $L$ are its $k$-subspaces, which gives the source's definition.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §1, "Basic definitions", p. 12.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieSubalgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Subalgebra.lean#L46 "LieSubalgebra"), in `Mathlib.Algebra.Lie.Subalgebra`.
