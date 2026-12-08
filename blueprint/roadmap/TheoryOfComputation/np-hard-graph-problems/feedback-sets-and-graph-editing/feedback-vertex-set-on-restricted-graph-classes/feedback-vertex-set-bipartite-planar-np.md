# FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on planar bipartite graphs belongs to NP](feedback-vertex-set-bipartite-planar-mem.md), and [SAT reduces to FEEDBACK VERTEX SET on planar bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS as a decision problem](feedback-vertex-set-bipartite-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on planar bipartite graphs belongs to NP](feedback-vertex-set-bipartite-planar-mem.md)
- [SAT reduces to FEEDBACK VERTEX SET on planar bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET, the problem restricted here.
- A. Takaoka, S. Tayu and S. Ueno, "On minimum feedback vertex sets in bipartite graphs and degree-constraint graphs", IEICE Transactions on Information and Systems E96-D(11) (2013), 2327-2332, doi:10.1587/transinf.E96.D.2327, Theorem 2 (conference version: "On minimum feedback vertex sets in graphs", Third International Conference on Networking and Computing (ICNC 2012), 429-434, doi:10.1109/ICNC.2012.81).
