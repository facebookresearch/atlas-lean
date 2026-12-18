# The rank bound for a finite free algebra

Let $A$ be a commutative ring with identity and $B$ an associative unital $A$-algebra. Suppose the underlying $A$-module is finitely generated and free. For any $x\in B$, choose a monic polynomial $m_{A,x}\in A[T]$ of least degree annihilating $x$. Its natural degree satisfies

$$\operatorname{natdeg}(m_{A,x})\le \operatorname{finrank}_A(B).$$

For a nonzero base ring, the right side is the number of elements of a basis of $B$ over $A$. In the zero-base-ring case the finite-rank convention on the right gives $1$, while the only polynomial has natural degree $0$. The statement gives an upper bound, not a requirement that $x$ generate $B$ as an algebra.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [minpoly.natDegree_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Finite.lean#L37 "minpoly.natDegree_le").
