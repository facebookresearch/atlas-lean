# MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS is NP-complete

The decision problem [MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS](minimum-weight-solution-to-linear-equati-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS belongs to NP](minimum-weight-solution-to-linear-equati-4.md), and [SAT reduces to MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS](sat-dec-poly-many-one-red-minimum-weight.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Weight Solution To Linear Equations Dec](minimum-weight-solution-to-linear-equati-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS belongs to NP](minimum-weight-solution-to-linear-equati-4.md)
- [SAT reduces to MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS](sat-dec-poly-many-one-red-minimum-weight.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP5] MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS (a result of Garey and Johnson, first published there).
- E. Amaldi and V. Kann, "On the approximability of minimizing nonzero variables or unsatisfied relations in linear systems", Theoretical Computer Science 209 (1998), 237-260, doi:10.1016/S0304-3975(97)00115-1 (records the NP-hardness of this problem, Min RVLS with equations, citing Garey and Johnson 1979).
