# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) is NP-complete

The decision problem GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP](graph-homomorphism-identification-mem-np.md), and [SAT reduces to GRAPH HOMOMORPHISM (identification of nonadjacent vertices)](sat-dec-poly-many-one-red-graph-homomorp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH HOMOMORPHISM (identification of nonadjacent vertices) as a decision problem](graph-homomorphism-identification-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP](graph-homomorphism-identification-mem-np.md)
- [SAT reduces to GRAPH HOMOMORPHISM (identification of nonadjacent vertices)](sat-dec-poly-many-one-red-graph-homomorp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT52] GRAPH HOMOMORPHISM.
- L. A. Levin, "Universal sequential search problems", Problemy Peredachi Informatsii 9(3) (1973), 115-116; English translation in Problems of Information Transmission 9 (1973), 265-266.
