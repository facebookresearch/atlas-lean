# COMMON POINT SET is NP-complete

The decision problem [COMMON POINT SET](common-point-set-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMMON POINT SET belongs to NP](common-point-set-mem-np.md), and [SAT reduces to COMMON POINT SET](sat-dec-poly-many-one-red-common-point-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Common Point Set Dec](common-point-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMMON POINT SET belongs to NP](common-point-set-mem-np.md)
- [SAT reduces to COMMON POINT SET](sat-dec-poly-many-one-red-common-point-s.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM COMMON POINT SET; Akutsu and Halldórsson (2000).
