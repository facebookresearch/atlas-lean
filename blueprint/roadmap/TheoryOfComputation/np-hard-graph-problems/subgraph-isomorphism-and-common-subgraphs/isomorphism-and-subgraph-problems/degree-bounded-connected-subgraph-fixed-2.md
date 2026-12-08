# DEGREE-BOUNDED CONNECTED SUBGRAPH is NP-complete for every fixed degree bound $d \ge 2$

For every natural number $d \ge 2$, the DEGREE-BOUNDED CONNECTED SUBGRAPH decision problem with degree bound $d$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP for every fixed degree bound `d ≥ 2`](degree-bounded-connected-subgraph-fixed-2-2.md), and [SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH for every fixed degree bound `d ≥ 2`](sat-dec-poly-many-one-red-degree-bounded.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEGREE-BOUNDED CONNECTED SUBGRAPH with a fixed degree bound as a decision problem](degree-bounded-connected-subgraph-fixed.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP for every fixed degree bound `d ≥ 2`](degree-bounded-connected-subgraph-fixed-2-2.md)
- [SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH for every fixed degree bound `d ≥ 2`](sat-dec-poly-many-one-red-degree-bounded.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT26] DEGREE-BOUNDED CONNECTED SUBGRAPH, p. 196 (comment: "Remains NP-complete for any fixed $d \ge 2$").
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355.
- M. Yannakakis, "Edge-deletion problems", SIAM Journal on Computing 10 (1981), 297-309, doi:10.1137/0210021.
