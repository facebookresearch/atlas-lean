# The Engel subalgebra of an element

Let $L$ be a Lie algebra over a commutative ring $R$ and let $x\in L$. Its Engel subalgebra consists of the $y\in L$ for which some power of the map $T:y\mapsto[x,y]$ sends $y$ to zero. The exponent may depend on $y$. Addition, zero, scalar multiplication and the Lie bracket on this subalgebra are inherited from $L$.

## Idea

Commuting with $x$ suffices, but is not necessary: if $[x,y]$ is nonzero and commutes with $x$, then $T^2y=0$ although $Ty\ne0$. Taking all powers rather than just the kernel captures such vectors.

Source: Mathlib, [`LieSubalgebra.engel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/EngelSubalgebra.lean#L48 "LieSubalgebra.engel").

## Statements

- [The Engel subalgebra of an element](statement.md)
