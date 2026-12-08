# PARTITION INTO CLIQUES ON LOCALLY CONNECTED GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON LOCALLY CONNECTED GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on locally connected graphs belongs to NP](partition-into-cliques-locally-connected-2-2.md), and [SAT reduces to PARTITION INTO CLIQUES on locally connected graphs](sat-dec-poly-many-one-red-partition-into-10.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON LOCALLY CONNECTED GRAPHS as a decision problem](partition-into-cliques-locally-connected.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on locally connected graphs belongs to NP](partition-into-cliques-locally-connected-2-2.md)
- [SAT reduces to PARTITION INTO CLIQUES on locally connected graphs](sat-dec-poly-many-one-red-partition-into-10.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_932` (locally connected), problem Clique cover: NP-complete, reference `ref_1506` (ISGCI note: adding a universal vertex to a connected graph yields a locally connected graph with the same clique cover number; communicated by P. Irzhavski).
