# CYCLIC ORDERING is NP-complete

The CYCLIC ORDERING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CYCLIC ORDERING belongs to NP](cyclic-ordering-mem-np.md), and [SAT reduces to CYCLIC ORDERING](sat-dec-poly-many-one-red-cyclic-orderin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CYCLIC ORDERING as a decision problem](cyclic-ordering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CYCLIC ORDERING belongs to NP](cyclic-ordering-mem-np.md)
- [SAT reduces to CYCLIC ORDERING](sat-dec-poly-many-one-red-cyclic-orderin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS2] CYCLIC ORDERING.
- Z. Galil and N. Megiddo, "Cyclic ordering is NP-complete", Theoretical Computer Science 5 (1977), 179-182, doi:10.1016/0304-3975(77)90005-6.
