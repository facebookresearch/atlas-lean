# PARTITION INTO CLIQUES ON CUBIC PLANAR GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON CUBIC PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on planar cubic graphs belongs to NP](partition-into-cliques-cubic-planar-mem.md), and [SAT reduces to PARTITION INTO CLIQUES on planar cubic graphs](sat-dec-poly-many-one-red-partition-into-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON CUBIC PLANAR GRAPHS as a decision problem](partition-into-cliques-cubic-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on planar cubic graphs belongs to NP](partition-into-cliques-cubic-planar-mem.md)
- [SAT reduces to PARTITION INTO CLIQUES on planar cubic graphs](sat-dec-poly-many-one-red-partition-into-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Cerioli, L. Faria, T. O. Ferreira, C. A. J. Martinhon, F. Protti and B. Reed, "Partition into cliques for cubic graphs: Planar case, complexity and approximation", Discrete Applied Mathematics 156(12) (2008), 2270-2278, doi:10.1016/j.dam.2007.10.015.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES.
