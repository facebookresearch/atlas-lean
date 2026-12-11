# Squarefree factors of a square product are associated

Let $M$ be a commutative monoid with zero in which nonzero factors can be cancelled and divisors split across products: if $a\mid bc$, there exist $a_1\mid b$ and $a_2\mid c$ such that $a=a_1a_2$.

Suppose $x,y\in M$ are squarefree, meaning that any element whose square divides $x$ or $y$ is a unit. If $xy=z^2$ for some $z\in M$, then $x$ and $y$ are **associated**: there is a unit $u\in M$ with $xu=y$. The conclusion is equality up to a unit, not necessarily equality of the two elements.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Squarefree.associated_of_isSquare_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L219 "Squarefree.associated_of_isSquare_mul").
