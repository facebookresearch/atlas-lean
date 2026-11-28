# MOON-OR-SUN is NP-complete

The decision problem [MOON-OR-SUN](moon-or-sun-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MOON-OR-SUN belongs to NP](moon-or-sun-mem-np.md), and [SAT reduces to MOON-OR-SUN](sat-dec-poly-many-one-red-moon-or-sun.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Moon Or Sun Dec](moon-or-sun-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MOON-OR-SUN belongs to NP](moon-or-sun-mem-np.md)
- [SAT reduces to MOON-OR-SUN](sat-dec-poly-many-one-red-moon-or-sun.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Iwamoto and Ide (2022).
