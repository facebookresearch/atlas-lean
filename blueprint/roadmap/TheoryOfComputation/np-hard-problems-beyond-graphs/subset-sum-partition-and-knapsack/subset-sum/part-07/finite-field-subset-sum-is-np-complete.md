# FINITE-FIELD SUBSET SUM is NP-complete

The decision problem [FINITE-FIELD SUBSET SUM](finite-field-subset-sum-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FINITE-FIELD SUBSET SUM belongs to NP](finite-field-subset-sum-mem-np.md), and [SAT reduces to FINITE-FIELD SUBSET SUM](sat-dec-poly-many-one-red-finite-field-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Finite Field Subset Sum Dec](finite-field-subset-sum-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FINITE-FIELD SUBSET SUM belongs to NP](finite-field-subset-sum-mem-np.md)
- [SAT reduces to FINITE-FIELD SUBSET SUM](sat-dec-poly-many-one-red-finite-field-s.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column", ACM Transactions on Algorithms 1 (2005), 160-176, doi:10.1145/1077464.1077476 (statement of FINITE-FIELD SUBSET SUM).
- A. Vardy, "The intractability of computing the minimum distance of a code", IEEE Transactions on Information Theory 43 (1997), 1757-1766, doi:10.1109/18.641542.
