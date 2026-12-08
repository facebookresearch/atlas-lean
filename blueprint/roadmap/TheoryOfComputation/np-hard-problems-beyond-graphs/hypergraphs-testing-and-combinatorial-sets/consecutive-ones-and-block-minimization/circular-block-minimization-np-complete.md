# CIRCULAR BLOCK MINIMIZATION is NP-complete

The decision problem CIRCULAR BLOCK MINIMIZATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CIRCULAR BLOCK MINIMIZATION belongs to NP](circular-block-minimization-mem-np.md), and [SAT reduces to CIRCULAR BLOCK MINIMIZATION](sat-dec-poly-many-one-red-circular-block.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CIRCULAR BLOCK MINIMIZATION as a decision problem](circular-block-minimization-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CIRCULAR BLOCK MINIMIZATION belongs to NP](circular-block-minimization-mem-np.md)
- [SAT reduces to CIRCULAR BLOCK MINIMIZATION](sat-dec-poly-many-one-red-circular-block.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR17] CONSECUTIVE BLOCK MINIMIZATION, p. 230, comment: "Remains NP-complete if "j = n" is replaced by "j = n and b_i1 = 0" [Booth, 1975]".
- K. S. Booth, *PQ-tree algorithms*, Ph.D. thesis, University of California, Berkeley (1975), as cited by Garey and Johnson (the thesis itself was not available).
