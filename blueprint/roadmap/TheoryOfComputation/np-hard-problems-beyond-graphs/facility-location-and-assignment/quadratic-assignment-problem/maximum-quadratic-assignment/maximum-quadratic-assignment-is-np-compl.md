# MAXIMUM QUADRATIC ASSIGNMENT is NP-complete

The decision problem [MAXIMUM QUADRATIC ASSIGNMENT](maximum-quadratic-assignment-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM QUADRATIC ASSIGNMENT belongs to NP](maximum-quadratic-assignment-mem-np.md), and [SAT reduces to MAXIMUM QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-maximum-quadra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Maximum Quadratic Assignment Dec](maximum-quadratic-assignment-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM QUADRATIC ASSIGNMENT belongs to NP](maximum-quadratic-assignment-mem-np.md)
- [SAT reduces to MAXIMUM QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-maximum-quadra.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MAXIMUM QUADRATIC ASSIGNMENT.
- E. M. Arkin, R. Hassin and M. Sviridenko, "Approximating the maximum quadratic assignment problem", Information Processing Letters 77 (2001), 13-16, doi:10.1016/S0020-0190(00)00151-4.
