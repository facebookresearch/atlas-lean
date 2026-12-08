# CONNECTED BIPARTITE SUBGRAPH is NP-complete

The CONNECTED BIPARTITE SUBGRAPH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED BIPARTITE SUBGRAPH belongs to NP](connected-bipartite-subgraph-mem-np.md), and [SAT reduces to CONNECTED BIPARTITE SUBGRAPH](sat-dec-poly-many-one-red-connected-bipa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONNECTED BIPARTITE SUBGRAPH as a decision problem](connected-bipartite-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED BIPARTITE SUBGRAPH belongs to NP](connected-bipartite-subgraph-mem-np.md)
- [SAT reduces to CONNECTED BIPARTITE SUBGRAPH](sat-dec-poly-many-one-red-connected-bipa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT25] BIPARTITE SUBGRAPH, comment: "Remains NP-complete … if we require that the subgraph be connected".
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 13 and the closing remark of Section 4).
