# ARRAY PARTITION is NP-complete

The decision problem ARRAY PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ARRAY PARTITION belongs to NP](array-partition-mem-np.md), and [SAT reduces to ARRAY PARTITION](sat-dec-poly-many-one-red-array-partitio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ARRAY PARTITION as a decision problem](array-partition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ARRAY PARTITION belongs to NP](array-partition-mem-np.md)
- [SAT reduces to ARRAY PARTITION](sat-dec-poly-many-one-red-array-partitio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Grigni and F. Manne, "On the complexity of the generalized block distribution", in *Parallel Algorithms for Irregularly Structured Problems (IRREGULAR '96)*, Lecture Notes in Computer Science 1117, Springer (1996), 319-326, doi:10.1007/BFb0030123, Theorem 2 ("GBD is NP-Complete"; the reduction from BALANCED COMPLETE BIPARTITE SUBGRAPH builds a square zero-one array with `p = q` and `K = 1`, and the conclusion notes that GBD "remains NP-complete for any derived cost function such as the sum of the elements in a block").
- P. Crescenzi and V. Kann, *A compendium of NP optimization problems* (2000), problem MINIMUM ARRAY PARTITION.
