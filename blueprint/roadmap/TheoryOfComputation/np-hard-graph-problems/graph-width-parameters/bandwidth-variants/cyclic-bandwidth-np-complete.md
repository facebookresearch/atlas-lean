# CYCLIC BANDWIDTH is NP-complete

The decision problem CYCLIC BANDWIDTH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CYCLIC BANDWIDTH belongs to NP](cyclic-bandwidth-mem-np.md), and [SAT reduces to CYCLIC BANDWIDTH](sat-dec-poly-many-one-red-cyclic-bandwid.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CYCLIC BANDWIDTH as a decision problem](cyclic-bandwidth-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CYCLIC BANDWIDTH belongs to NP](cyclic-bandwidth-mem-np.md)
- [SAT reduces to CYCLIC BANDWIDTH](sat-dec-poly-many-one-red-cyclic-bandwid.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y.-T. Leung, O. Vornberger and J. D. Witthoff, "On some variants of the bandwidth minimization problem", SIAM Journal on Computing 13 (1984), 650-667, doi:10.1137/0213040 (abstract: "the cycle-bandwidth problem which for a given graph G and positive integer k, asks if there is a circular layout such that every pair of adjacent vertexes have a distance at most k ... We show that the cycle-bandwidth problem is NP-complete for each fixed k ≥ 2").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the linear version).
