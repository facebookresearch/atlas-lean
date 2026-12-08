# SEQUENCING WITH DEADLINES AND EQUAL SET-UP TIMES is NP-complete

The decision problem SEQUENCING WITH DEADLINES AND EQUAL SET-UP TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times belongs to NP](sequencing-with-deadlines-and-equal-set-4-2.md), and [SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times](sat-dec-poly-many-one-red-sequencing-wit-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING WITH DEADLINES AND EQUAL SET-UP TIMES as a decision problem](sequencing-with-deadlines-and-equal-set-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times belongs to NP](sequencing-with-deadlines-and-equal-set-4-2.md)
- [SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times](sat-dec-poly-many-one-red-sequencing-wit-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS6] SEQUENCING WITH DEADLINES AND SET-UP TIMES (comment: remains NP-complete even if all set-up times are equal).
- J. Bruno and P. Downey, "Complexity of task sequencing with deadlines, set-up times and changeover costs", SIAM Journal on Computing 7 (1978), 393-404, doi:10.1137/0207031.
