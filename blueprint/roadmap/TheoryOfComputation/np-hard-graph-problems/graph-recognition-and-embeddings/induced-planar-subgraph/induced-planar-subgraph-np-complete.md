# INDUCED PLANAR SUBGRAPH is NP-complete

The decision problem INDUCED PLANAR SUBGRAPH belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED PLANAR SUBGRAPH belongs to NP](induced-planar-subgraph-mem-np.md), and [SAT reduces to INDUCED PLANAR SUBGRAPH](sat-dec-poly-many-one-red-induced-planar.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDUCED PLANAR SUBGRAPH as a decision problem](induced-planar-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED PLANAR SUBGRAPH belongs to NP](induced-planar-subgraph-mem-np.md)
- [SAT reduces to INDUCED PLANAR SUBGRAPH](sat-dec-poly-many-one-red-induced-planar.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT27] PLANAR SUBGRAPH, p. 197 (comment: "Corresponding problem in which `G'` is the subgraph induced by a set `V'` of at least `K` vertices is also NP-complete").
- M. S. Krishnamoorthy and N. Deo, "Node-deletion NP-complete problems", SIAM Journal on Computing 8 (1979), 619-625, doi:10.1137/0208049 (property (v), planar).
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355.
