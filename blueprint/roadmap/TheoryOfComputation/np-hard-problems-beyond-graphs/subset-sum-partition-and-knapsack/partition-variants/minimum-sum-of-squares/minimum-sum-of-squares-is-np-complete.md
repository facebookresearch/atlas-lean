# MINIMUM SUM OF SQUARES is NP-complete

The decision problem [MINIMUM SUM OF SQUARES](minimum-sum-of-squares-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM SUM OF SQUARES belongs to NP](minimum-sum-of-squares-mem-np.md), and [SAT reduces to MINIMUM SUM OF SQUARES](sat-dec-poly-many-one-red-minimum-sum-of-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Sum Of Squares Dec](minimum-sum-of-squares-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM SUM OF SQUARES belongs to NP](minimum-sum-of-squares-mem-np.md)
- [SAT reduces to MINIMUM SUM OF SQUARES](sat-dec-poly-many-one-red-minimum-sum-of-3.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP19] MINIMUM SUM OF SQUARES, p. 225 ("Reference: Transformation from PARTITION or 3-PARTITION. Comment: NP-complete in the strong sense.").
