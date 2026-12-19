# Simple undirected graph

On a set $V$, a simple undirected graph is specified by an adjacency relation $A$ on $V$ such that $A(u,v)$ implies $A(v,u)$ for all $u,v\in V$ and $A(v,v)$ never holds. The edges are the unordered pairs of adjacent vertices, without repetitions. There is no finiteness assumption on $V$.

## Sources

- Mathlib: [SimpleGraph](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L93 "SimpleGraph").
