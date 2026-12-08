# PARTITION INTO CLIQUES ON CIRCLE GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON CIRCLE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on circle graphs belongs to NP](partition-into-cliques-circle-graph-mem.md), and [SAT reduces to PARTITION INTO CLIQUES on circle graphs](sat-dec-poly-many-one-red-partition-into-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON CIRCLE GRAPHS as a decision problem](partition-into-cliques-circle-graph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on circle graphs belongs to NP](partition-into-cliques-circle-graph-mem.md)
- [SAT reduces to PARTITION INTO CLIQUES on circle graphs](sat-dec-poly-many-one-red-partition-into-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. M. Keil and L. Stewart, "Approximating the minimum clique cover and other hard problems in subtree filament graphs", Discrete Applied Mathematics 154(14) (2006), 1983-1995, doi:10.1016/j.dam.2006.03.003, Theorem 2.1.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES.
