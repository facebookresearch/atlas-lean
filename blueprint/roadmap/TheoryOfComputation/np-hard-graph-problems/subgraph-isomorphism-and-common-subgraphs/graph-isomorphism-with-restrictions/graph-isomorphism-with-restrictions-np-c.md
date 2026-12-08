# GRAPH ISOMORPHISM WITH RESTRICTIONS is NP-complete

The decision problem GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP](graph-isomorphism-with-restrictions-mem.md), and [SAT reduces to GRAPH ISOMORPHISM WITH RESTRICTIONS](sat-dec-poly-many-one-red-graph-isomorph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH ISOMORPHISM WITH RESTRICTIONS as a decision problem](graph-isomorphism-with-restrictions-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP](graph-isomorphism-with-restrictions-mem.md)
- [SAT reduces to GRAPH ISOMORPHISM WITH RESTRICTIONS](sat-dec-poly-many-one-red-graph-isomorph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Lubiw, "Some NP-complete problems similar to graph isomorphism", SIAM Journal on Computing 10 (1981), 11-21, doi:10.1137/0210002 (original not available here).
- V. Arvind, J. Köbler, S. Kuhnert and J. Torán, "Finding small weight isomorphisms with additional constraints is fixed-parameter tractable", IPEC 2017, LIPIcs 89 (2018), 2:1-2:13, doi:10.4230/LIPIcs.IPEC.2017.2 (abstract: the problem statement quoted below, attributed to Lubiw, "In the non-parameterized setting, all these problems are NP-complete").
