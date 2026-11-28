# DETOUR is NP-complete

The decision problem [DETOUR](detour-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DETOUR belongs to NP](detour-mem-np.md), and [SAT reduces to DETOUR](sat-dec-poly-many-one-red-detour.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Detour Dec](detour-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DETOUR belongs to NP](detour-mem-np.md)
- [SAT reduces to DETOUR](sat-dec-poly-many-one-red-detour.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Tang (2020), Sections 2 and 3.5.
