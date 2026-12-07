# IDENTIFYING CODE is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a connected simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a natural number $K \le n$, decide whether some set $C$ of at most $K$ vertices meets every closed neighborhood and meets the closed neighborhoods of any two distinct vertices in different sets.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [IDENTIFYING CODE belongs to NP](identifying-code-mem-np.md), and [SAT reduces to IDENTIFYING CODE](sat-dec-poly-many-one-red-identifying-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [IDENTIFYING CODE as a decision problem](identifying-code-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [IDENTIFYING CODE belongs to NP](identifying-code-mem-np.md)
- [SAT reduces to IDENTIFYING CODE](sat-dec-poly-many-one-red-identifying-co.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. Charon, O. Hudry and A. Lobstein, "Minimizing the size of an identifying or locating-dominating code in a graph is NP-hard", Theoretical Computer Science 290 (2003), 2109-2120, doi:10.1016/S0304-3975(02)00536-4, Theorem 2.1 (with r = 1).
