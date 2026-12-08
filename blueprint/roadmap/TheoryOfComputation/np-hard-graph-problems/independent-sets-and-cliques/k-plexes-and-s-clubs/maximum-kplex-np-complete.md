# MAXIMUM K-PLEX is NP-complete for every fixed k ≥ 1

For every natural number $k \ge 1$, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a positive integer $c$, decide whether some set $S$ of exactly $c$ vertices has every vertex of $S$ adjacent to at least $|S| - k$ vertices of $S$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM K-PLEX belongs to NP for every fixed positive integer `k`](maximum-kplex-mem-np.md), and [SAT reduces to MAXIMUM K-PLEX for every fixed positive integer `k`](sat-dec-poly-many-one-red-maximum-kplex.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM K-PLEX as a decision problem](maximum-kplex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM K-PLEX belongs to NP for every fixed positive integer `k`](maximum-kplex-mem-np.md)
- [SAT reduces to MAXIMUM K-PLEX for every fixed positive integer `k`](sat-dec-poly-many-one-red-maximum-kplex.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Balasundaram, S. Butenko and I. V. Hicks, "Clique relaxations in social network analysis: the maximum k-plex problem", Operations Research 59(1) (2011), 133-142, doi:10.1287/opre.1100.0851.
