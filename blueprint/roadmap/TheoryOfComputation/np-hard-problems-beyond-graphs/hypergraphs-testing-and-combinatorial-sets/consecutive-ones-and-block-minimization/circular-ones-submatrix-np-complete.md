# CIRCULAR ONES SUBMATRIX is NP-complete

The decision problem CIRCULAR ONES SUBMATRIX belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CIRCULAR ONES SUBMATRIX belongs to NP](circular-ones-submatrix-mem-np.md), and [SAT reduces to CIRCULAR ONES SUBMATRIX](sat-dec-poly-many-one-red-circular-ones.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CIRCULAR ONES SUBMATRIX as a decision problem](circular-ones-submatrix-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CIRCULAR ONES SUBMATRIX belongs to NP](circular-ones-submatrix-mem-np.md)
- [SAT reduces to CIRCULAR ONES SUBMATRIX](sat-dec-poly-many-one-red-circular-ones.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR14] CONSECUTIVE ONES SUBMATRIX, p. 229 (comment: the variant in which `B` must have the "circular ones" property, i.e., the columns of `B` can be permuted so that in each row either all the `1`'s or all the `0`'s occur consecutively, is also NP-complete; main-entry reference [Booth, 1975]).
- K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975), as cited by Garey and Johnson (the thesis itself was not available).
