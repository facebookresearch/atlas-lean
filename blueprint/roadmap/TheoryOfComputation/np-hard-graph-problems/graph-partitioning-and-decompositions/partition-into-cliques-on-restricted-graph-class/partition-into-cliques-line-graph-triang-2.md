# PARTITION INTO CLIQUES ON LINE GRAPHS OF TRIANGLE-FREE GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON LINE GRAPHS OF TRIANGLE-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP](partition-into-cliques-line-graph-triang-2-2.md), and [SAT reduces to PARTITION INTO CLIQUES on line graphs of triangle-free graphs](sat-dec-poly-many-one-red-partition-into-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON LINE GRAPHS OF TRIANGLE-FREE GRAPHS as a decision problem](partition-into-cliques-line-graph-triang.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP](partition-into-cliques-line-graph-triang-2-2.md)
- [SAT reduces to PARTITION INTO CLIQUES on line graphs of triangle-free graphs](sat-dec-poly-many-one-red-partition-into-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Munaro, "Bounded clique cover of some sparse graphs", Discrete Mathematics 340(9) (2017), 2208-2216, doi:10.1016/j.disc.2017.04.004.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES and problem [GT1] VERTEX COVER.
- ISGCI (https://www.graphclasses.org/classes/gc_708.html), problem "Clique cover" on line graphs of triangle-free graphs: NP-complete, with the attribution to Munaro (2017).
