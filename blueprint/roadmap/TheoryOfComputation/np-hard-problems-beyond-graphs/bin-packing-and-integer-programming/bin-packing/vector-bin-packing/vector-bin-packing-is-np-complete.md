# VECTOR BIN PACKING is NP-complete

The decision problem [VECTOR BIN PACKING](vector-bin-packing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VECTOR BIN PACKING belongs to NP](vector-bin-packing-mem-np.md), and [SAT reduces to VECTOR BIN PACKING](sat-dec-poly-many-one-red-vector-bin-pac.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Vector Bin Packing Dec](vector-bin-packing-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [VECTOR BIN PACKING belongs to NP](vector-bin-packing-mem-np.md)
- [SAT reduces to VECTOR BIN PACKING](sat-dec-poly-many-one-red-vector-bin-pac.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. J. Woeginger, "There is no asymptotic PTAS for two-dimensional vector packing", Information Processing Letters 64 (1997), 293-297, doi:10.1016/S0020-0190(97)00179-8 (problem statement: "the input consists of a list L of vectors in [0, 1]^d. The goal is to partition the vectors in L into the minimum number of subsets, such that in every subset the sum of all vectors is at most one in every coordinate"; "The vector packing problem is easily seen to be NP-complete, since it contains classical bin packing as a special case").
- M. R. Garey, R. L. Graham, D. S. Johnson and A. C.-C. Yao, "Resource constrained scheduling as generalized bin packing", Journal of Combinatorial Theory, Series A 21 (1976), 257-298, doi:10.1016/0097-3165(76)90001-7 (the model).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR1] BIN PACKING (the case `d = 1`).
