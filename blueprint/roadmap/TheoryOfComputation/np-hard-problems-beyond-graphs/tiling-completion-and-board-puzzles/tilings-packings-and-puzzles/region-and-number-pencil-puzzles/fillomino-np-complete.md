# FILLOMINO is NP-complete

The decision problem FILLOMINO belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FILLOMINO belongs to NP](fillomino-mem-np.md), and [SAT reduces to FILLOMINO](sat-dec-poly-many-one-red-fillomino.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Fillomino Dec](fillomino-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FILLOMINO belongs to NP](fillomino-mem-np.md)
- [SAT reduces to FILLOMINO](sat-dec-poly-many-one-red-fillomino.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Yato, "Complexity and completeness of finding another solution and its application to puzzles", Master's thesis, University of Tokyo (2003), Section 3.3, Theorem 3.8.
