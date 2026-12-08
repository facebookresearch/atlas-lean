# CONNECTED EDGE-SUBGRAPH is NP-complete on graphs of maximum degree 3

The CONNECTED EDGE-SUBGRAPH on graphs of maximum degree 3 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED EDGE-SUBGRAPH belongs to NP on graphs of maximum degree 3](connected-edge-subgraph-max-degree-three-2-2.md), and [SAT reduces to CONNECTED EDGE-SUBGRAPH on graphs of maximum degree 3](sat-dec-poly-many-one-red-connected-edge.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONNECTED EDGE-SUBGRAPH on graphs of maximum degree 3 as a decision problem](connected-edge-subgraph-max-degree-three.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED EDGE-SUBGRAPH belongs to NP on graphs of maximum degree 3](connected-edge-subgraph-max-degree-three-2-2.md)
- [SAT reduces to CONNECTED EDGE-SUBGRAPH on graphs of maximum degree 3](sat-dec-poly-many-one-red-connected-edge.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT28] EDGE-SUBGRAPH, comment.
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 12 and its Remark (2)).
