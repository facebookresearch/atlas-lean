# PARTITION INTO CLIQUES ON LINE GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES belongs to NP for line graphs](partition-into-cliques-line-graphs-mem-n.md), and [SAT reduces to PARTITION INTO CLIQUES for line graphs](sat-dec-poly-many-one-red-partition-into-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON LINE GRAPHS as a decision problem](partition-into-cliques-line-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES belongs to NP for line graphs](partition-into-cliques-line-graphs-mem-n.md)
- [SAT reduces to PARTITION INTO CLIQUES for line graphs](sat-dec-poly-many-one-red-partition-into-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES (comment: "Remains NP-complete for edge graphs [Arjomandi, 1977]"); D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "Edge (or Line)", partition into cliques); A. Munaro, "Bounded clique cover of some sparse graphs", Discrete Mathematics 340 (2017), 2208-2216, doi:10.1016/j.disc.2017.04.004 (NP-complete already for line graphs of triangle-free graphs, a subclass).
