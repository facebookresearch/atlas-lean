# UNSATISFYING LINEAR SUBSYSTEM is NP-complete

The decision problem [UNSATISFYING LINEAR SUBSYSTEM](unsatisfying-linear-subsystem-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSATISFYING LINEAR SUBSYSTEM belongs to NP](unsatisfying-linear-subsystem-mem-np.md), and [SAT reduces to UNSATISFYING LINEAR SUBSYSTEM](sat-dec-poly-many-one-red-unsatisfying-l.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unsatisfying Linear Subsystem Dec](unsatisfying-linear-subsystem-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSATISFYING LINEAR SUBSYSTEM belongs to NP](unsatisfying-linear-subsystem-mem-np.md)
- [SAT reduces to UNSATISFYING LINEAR SUBSYSTEM](sat-dec-poly-many-one-red-unsatisfying-l.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM UNSATISFYING LINEAR SUBSYSTEM (the optimization problem whose decision version is stated here).
- E. Amaldi and V. Kann, "The complexity and approximability of finding maximum feasible subsystems of linear relations", Theoretical Computer Science 147 (1995), 181-210, doi:10.1016/0304-3975(94)00254-G (MAX FLS with equations is NP-hard).
- E. Amaldi and V. Kann, "On the approximability of minimizing nonzero variables or unsatisfied relations in linear systems", Theoretical Computer Science 209 (1998), 237-260, doi:10.1016/S0304-3975(97)00115-1 (approximability of Min ULR).
