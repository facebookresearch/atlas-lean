# EDGE DELETION k-PARTITION is NP-complete

For every natural number $k \ge 2$, the decision problem EDGE DELETION k-PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE DELETION k-PARTITION belongs to NP for every fixed `k ≥ 2`](edge-deletion-kpartition-mem-np.md), and [SAT reduces to EDGE DELETION k-PARTITION for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-edge-deletion.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE DELETION k-PARTITION as a decision problem](edge-deletion-kpartition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE DELETION k-PARTITION belongs to NP for every fixed `k ≥ 2`](edge-deletion-kpartition-mem-np.md)
- [SAT reduces to EDGE DELETION k-PARTITION for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-edge-deletion.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM EDGE DELETION K-PARTITION.
- V. Kann, S. Khanna, J. Lagergren and A. Panconesi, "On the hardness of approximating Max k-Cut and its dual", Chicago J. Theoret. Comput. Sci. 1997, Article 2 (the Min k-Partition problem).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT (the case `k = 2`, by complementing the bound).
