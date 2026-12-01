# 3-DIMENSIONAL ASSIGNMENT is NP-complete

The decision problem [3-DIMENSIONAL ASSIGNMENT](three-dimensional-assignment-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-DIMENSIONAL ASSIGNMENT belongs to NP](three-dimensional-assignment-mem-np.md), and [SAT reduces to 3-DIMENSIONAL ASSIGNMENT](sat-dec-poly-many-one-red-three-dimensio-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Three Dimensional Assignment Dec](three-dimensional-assignment-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-DIMENSIONAL ASSIGNMENT belongs to NP](three-dimensional-assignment-mem-np.md)
- [SAT reduces to 3-DIMENSIONAL ASSIGNMENT](sat-dec-poly-many-one-red-three-dimensio-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM 3-DIMENSIONAL ASSIGNMENT; Crama and Spieksma (1992); Karp (1972).
