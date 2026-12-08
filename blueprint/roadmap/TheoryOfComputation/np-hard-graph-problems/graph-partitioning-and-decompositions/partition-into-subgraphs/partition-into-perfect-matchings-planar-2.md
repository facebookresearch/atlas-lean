# PARTITION INTO PERFECT MATCHINGS FOR PLANAR CUBIC GRAPHS is NP-complete

The decision problem PARTITION INTO PERFECT MATCHINGS FOR PLANAR CUBIC GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO PERFECT MATCHINGS belongs to NP for planar cubic graphs](partition-into-perfect-matchings-planar-2-2.md), and [SAT reduces to PARTITION INTO PERFECT MATCHINGS for planar cubic graphs](sat-dec-poly-many-one-red-partition-into-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO PERFECT MATCHINGS FOR PLANAR CUBIC GRAPHS as a decision problem](partition-into-perfect-matchings-planar.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO PERFECT MATCHINGS belongs to NP for planar cubic graphs](partition-into-perfect-matchings-planar-2-2.md)
- [SAT reduces to PARTITION INTO PERFECT MATCHINGS for planar cubic graphs](sat-dec-poly-many-one-red-partition-into-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT16] PARTITION INTO PERFECT MATCHINGS, comment: remains NP-complete for planar cubic graphs.
- T. J. Schaefer, "The complexity of satisfiability problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 216-226, doi:10.1145/800133.804350.
- E. D. Demaine, K. Karntikoon and N. Pitimanaaree, "2-Colorable perfect matching is NP-complete in 2-connected 3-regular planar graphs", Theory of Computing Systems 69 (2025), doi:10.1007/s00224-025-10221-2.
