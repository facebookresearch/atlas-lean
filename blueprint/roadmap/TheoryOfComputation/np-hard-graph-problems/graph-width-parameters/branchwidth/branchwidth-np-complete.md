# BRANCHWIDTH is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a natural number $K$, decide whether $G$ has branchwidth at most $K$: whether $G$ has at most one edge, or there is a tree whose vertices all have degree $1$ or $3$, with the edges of $G$ in bijection with its leaves, such that for every tree edge at most $K$ vertices of $G$ are incident with edges on both sides of it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BRANCHWIDTH belongs to NP](branchwidth-mem-np.md), and [SAT reduces to BRANCHWIDTH](sat-dec-poly-many-one-red-branchwidth.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BRANCHWIDTH as a decision problem](branchwidth-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BRANCHWIDTH belongs to NP](branchwidth-mem-np.md)
- [SAT reduces to BRANCHWIDTH](sat-dec-poly-many-one-red-branchwidth.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. D. Seymour and R. Thomas, "Call routing and the ratcatcher", Combinatorica 14 (1994), 217-241, doi:10.1007/BF01215352 (branchwidth "is NP-hard for general graphs"; definitions in Section 1, (1.1)).
