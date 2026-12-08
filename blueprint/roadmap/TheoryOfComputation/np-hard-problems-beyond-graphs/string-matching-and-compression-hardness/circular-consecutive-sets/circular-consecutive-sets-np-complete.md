# CIRCULAR CONSECUTIVE SETS is NP-complete

The CIRCULAR CONSECUTIVE SETS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CIRCULAR CONSECUTIVE SETS belongs to NP](circular-consecutive-sets-mem-np.md), and [SAT reduces to CIRCULAR CONSECUTIVE SETS](sat-dec-poly-many-one-red-circular-conse.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CIRCULAR CONSECUTIVE SETS as a decision problem](circular-consecutive-sets-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CIRCULAR CONSECUTIVE SETS belongs to NP](circular-consecutive-sets-mem-np.md)
- [SAT reduces to CIRCULAR CONSECUTIVE SETS](sat-dec-poly-many-one-red-circular-conse.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS, p. 230, comment ("The variant in which we ask only that the elements of each Σᵢ occur in a consecutive block of |Σᵢ| symbols of the string ww (i.e., we allow blocks that circulate from the end of w back to its beginning) is also NP-complete [Booth, 1975]").
- K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975).
