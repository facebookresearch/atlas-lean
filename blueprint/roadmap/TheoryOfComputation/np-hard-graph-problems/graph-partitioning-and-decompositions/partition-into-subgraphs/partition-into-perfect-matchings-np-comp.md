# PARTITION INTO PERFECT MATCHINGS is NP-complete

The decision problem PARTITION INTO PERFECT MATCHINGS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO PERFECT MATCHINGS belongs to NP](partition-into-perfect-matchings-mem-np.md), and [SAT reduces to PARTITION INTO PERFECT MATCHINGS](sat-dec-poly-many-one-red-partition-into-10.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO PERFECT MATCHINGS as a decision problem](partition-into-perfect-matchings-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO PERFECT MATCHINGS belongs to NP](partition-into-perfect-matchings-mem-np.md)
- [SAT reduces to PARTITION INTO PERFECT MATCHINGS](sat-dec-poly-many-one-red-partition-into-10.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT16] PARTITION INTO PERFECT MATCHINGS.
- T. J. Schaefer, "The complexity of satisfiability problems", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 216-226, doi:10.1145/800133.804350 (already for `K = 2`, by a transformation from NOT-ALL-EQUAL 3SAT).
- See also E. D. Demaine, K. Karntikoon, and N. Pitimanaaree, "2-Colorable perfect matching is NP-complete in 2-connected 3-regular planar graphs", Theory of Computing Systems (2025), doi:10.1007/s00224-025-10221-2.
