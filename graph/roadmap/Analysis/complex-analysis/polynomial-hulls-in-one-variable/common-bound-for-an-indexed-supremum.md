# A common upper bound bounds the indexed supremum

Let $L$ be a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md), let $(u_i)_{i\in I}$ be a family in $L$ and let $b\in L$. If $u_i\le b$ for every $i\in I$, then

$$
\sup_{i\in I} u_i\le b.
$$

The index set may be empty, in which case its family has supremum equal to the least element of $L$.

## Sources

- [Mathlib, `iSup_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteLattice/Basic.lean#L235-L236), with [`iSup_of_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Basic.lean#L927-L928) for the empty family.
