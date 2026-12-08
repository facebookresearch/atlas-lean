# COMPARABILITY SUBGRAPH is NP-complete

The COMPARABILITY SUBGRAPH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARABILITY SUBGRAPH belongs to NP](comparability-subgraph-mem-np.md), and [SAT reduces to COMPARABILITY SUBGRAPH](sat-dec-poly-many-one-red-comparability.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMPARABILITY SUBGRAPH as a decision problem](comparability-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARABILITY SUBGRAPH belongs to NP](comparability-subgraph-mem-np.md)
- [SAT reduces to COMPARABILITY SUBGRAPH](sat-dec-poly-many-one-red-comparability.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT29] TRANSITIVE SUBGRAPH, comment.
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 14).
- M. Yannakakis, "Edge-deletion problems", SIAM Journal on Computing 10 (1981), 297-309, doi:10.1137/0210021.
