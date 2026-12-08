# CUBIC SUBGRAPH is NP-complete

The CUBIC SUBGRAPH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CUBIC SUBGRAPH belongs to NP](cubic-subgraph-mem-np.md), and [SAT reduces to CUBIC SUBGRAPH](sat-dec-poly-many-one-red-cubic-subgraph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CUBIC SUBGRAPH as a decision problem](cubic-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CUBIC SUBGRAPH belongs to NP](cubic-subgraph-mem-np.md)
- [SAT reduces to CUBIC SUBGRAPH](sat-dec-poly-many-one-red-cubic-subgraph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT32] CUBIC SUBGRAPH (credited there to V. Chvátal, 1976); I. A. Stewart, "Deciding whether a planar graph has a cubic subgraph is NP-complete", Discrete Mathematics 126 (1994), 349-357, doi:10.1016/0012-365X(94)90277-1.
