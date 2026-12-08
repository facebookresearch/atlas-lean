# PARTITION INTO CLIQUES ON DUALLY CHORDAL GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON DUALLY CHORDAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on dually chordal graphs belongs to NP](partition-into-cliques-dually-chordal-me.md), and [SAT reduces to PARTITION INTO CLIQUES on dually chordal graphs](sat-dec-poly-many-one-red-partition-into-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON DUALLY CHORDAL GRAPHS as a decision problem](partition-into-cliques-dually-chordal-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on dually chordal graphs belongs to NP](partition-into-cliques-dually-chordal-me.md)
- [SAT reduces to PARTITION INTO CLIQUES on dually chordal graphs](sat-dec-poly-many-one-red-partition-into-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES (the parent problem).
- A. Brandstädt, F. F. Dragan, V. D. Chepoi and V. I. Voloshin, "Dually chordal graphs", SIAM Journal on Discrete Mathematics 11(3) (1998), 437-455, doi:10.1137/S0895480193253415 (the class).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185` (dually chordal), problem Clique cover: NP-complete (ISGCI reference note 1504: adding a universal vertex to any graph gives a dually chordal graph with the same clique cover number).
