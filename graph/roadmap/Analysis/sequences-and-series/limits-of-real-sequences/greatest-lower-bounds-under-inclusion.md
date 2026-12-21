# Greatest lower bounds under inclusion

Let $S\subseteq T$ be subsets of a preordered set $P$. If $s\in P$ is a greatest lower bound of $S$ and $t\in P$ is a greatest lower bound of $T$, then $t\le s$. Neither set is required to be nonempty.

## Sources

- [Mathlib, `IsGLB.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Basic.lean#L251-L253), the order dual of `IsLUB.mono`.
