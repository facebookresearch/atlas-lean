# PACKING INTEGER PROGRAMMING is NP-complete

The decision problem [PACKING INTEGER PROGRAMMING](packing-integer-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PACKING INTEGER PROGRAMMING belongs to NP](packing-integer-programming-mem-np.md), and [SAT reduces to PACKING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-packing-intege.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Packing Integer Programming Dec](packing-integer-programming-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PACKING INTEGER PROGRAMMING belongs to NP](packing-integer-programming-mem-np.md)
- [SAT reduces to PACKING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-packing-intege.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM PACKING INTEGER PROGRAMMING; Srinivasan (1995); Karp (1972) for the SET PACKING case.
