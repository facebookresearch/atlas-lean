# CIRCULAR ONES MATRIX AUGMENTATION is NP-complete

The decision problem [CIRCULAR ONES MATRIX AUGMENTATION](circular-ones-matrix-augmentation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CIRCULAR ONES MATRIX AUGMENTATION belongs to NP](circular-ones-matrix-augmentation-mem-np.md), and [SAT reduces to CIRCULAR ONES MATRIX AUGMENTATION](sat-dec-poly-many-one-red-circular-ones.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Circular Ones Matrix Augmentation Dec](circular-ones-matrix-augmentation-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CIRCULAR ONES MATRIX AUGMENTATION belongs to NP](circular-ones-matrix-augmentation-mem-np.md)
- [SAT reduces to CIRCULAR ONES MATRIX AUGMENTATION](sat-dec-poly-many-one-red-circular-ones.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX AUGMENTATION, pp. 229-230, comment: "Variant in which we ask instead that A' have the circular ones property is also NP-complete" (no separate attribution; the entry cites [Booth, 1975] and [Papadimitriou, 1976a] for the consecutive ones problem; K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975); not available).
