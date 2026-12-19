# Testing a predicate on a union

Let $I$ be an index type, $S_i\subseteq A$ a set for each $i\in I$, $Q$ a predicate on $I$ and $P$ a predicate on $A$. Then

$$
\left(\forall x\in\bigcup_{i:\,Q(i)} S_i,\ P(x)\right)
\quad\Longleftrightarrow\quad
\left(\forall i\in I,\ Q(i)\Rightarrow \forall x\in S_i,\ P(x)\right).
$$

There is no requirement of disjointness or of a nonempty indexing family.

## Sources

- Mathlib, [`Set.forall_mem_biUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Indexed.lean#L265-L267 "Set.forall_mem_biUnion").
