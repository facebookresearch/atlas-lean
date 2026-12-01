# GATE MATRIX LAYOUT is NP-complete

The decision problem [GATE MATRIX LAYOUT](gate-matrix-layout-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GATE MATRIX LAYOUT belongs to NP](gate-matrix-layout-mem-np.md), and [SAT reduces to GATE MATRIX LAYOUT](sat-dec-poly-many-one-red-gate-matrix-la.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Gate Matrix Layout Dec](gate-matrix-layout-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GATE MATRIX LAYOUT belongs to NP](gate-matrix-layout-mem-np.md)
- [SAT reduces to GATE MATRIX LAYOUT](sat-dec-poly-many-one-red-gate-matrix-la.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kashiwabara and Fujisawa (1979); Deo, Krishnamoorthy and Langston (1987); Govindan, Langston and Ramachandramurthi (1992).
