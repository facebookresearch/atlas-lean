# MINIMUM BROADCAST TIME FOR FIXED K is NP-complete for every fixed K ≥ 4

For every natural number $K \ge 4$, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a list $V_0$ of distinct originators, decide whether information held by $V_0$ can reach every vertex in $K$ rounds, where in each round every informed vertex may pass it along one edge to an uninformed neighbor and no vertex is informed twice in a round.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM BROADCAST TIME belongs to NP for every fixed `K ≥ 4`](minimum-broadcast-time-fixed-k-mem-np.md), and [SAT reduces to MINIMUM BROADCAST TIME for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-minimum-broadc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM BROADCAST TIME FOR FIXED K as a decision problem](minimum-broadcast-time-fixed-kdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM BROADCAST TIME belongs to NP for every fixed `K ≥ 4`](minimum-broadcast-time-fixed-k-mem-np.md)
- [SAT reduces to MINIMUM BROADCAST TIME for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-minimum-broadc.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND49] MINIMUM BROADCAST TIME, p. 219 (comment: "Remains NP-complete for any fixed K ≥ 4"; the entry's reference is [Garey and Johnson, unpublished], "Transformation from 3DM").
