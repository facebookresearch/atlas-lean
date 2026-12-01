# MAXIMUM QUADRATIC ASSIGNMENT is NP-complete

The decision problem [MAXIMUM QUADRATIC ASSIGNMENT](maximum-quadratic-assignment-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM QUADRATIC ASSIGNMENT belongs to NP](maximum-quadratic-assignment-mem-np.md), and [SAT reduces to MAXIMUM QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-maximum-quadra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Maximum Quadratic Assignment Dec](maximum-quadratic-assignment-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM QUADRATIC ASSIGNMENT belongs to NP](maximum-quadratic-assignment-mem-np.md)
- [SAT reduces to MAXIMUM QUADRATIC ASSIGNMENT](sat-dec-poly-many-one-red-maximum-quadra.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM QUADRATIC ASSIGNMENT; Arkin, Hassin and Sviridenko (2001).
