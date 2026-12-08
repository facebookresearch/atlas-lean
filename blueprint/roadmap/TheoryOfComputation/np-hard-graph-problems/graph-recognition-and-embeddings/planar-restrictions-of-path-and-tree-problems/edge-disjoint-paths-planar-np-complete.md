# EDGE-DISJOINT PATHS FOR PLANAR GRAPHS is NP-complete

The decision problem EDGE-DISJOINT PATHS FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE-DISJOINT PATHS in planar graphs belongs to NP](edge-disjoint-paths-planar-mem-np.md), and [SAT reduces to EDGE-DISJOINT PATHS in planar graphs](sat-dec-poly-many-one-red-edge-disjoint.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE-DISJOINT PATHS FOR PLANAR GRAPHS as a decision problem](edge-disjoint-paths-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE-DISJOINT PATHS in planar graphs belongs to NP](edge-disjoint-paths-planar-mem-np.md)
- [SAT reduces to EDGE-DISJOINT PATHS in planar graphs](sat-dec-poly-many-one-red-edge-disjoint.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Middendorf and F. Pfeiffer, "On the complexity of the disjoint paths problem", Combinatorica 13(1) (1993), 97-107, doi:10.1007/BF01202792 (the edge-disjoint paths problem is NP-complete for planar graphs, even when the graph together with the demand edges `sᵢtᵢ` is planar).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS (the vertex-disjoint version).
