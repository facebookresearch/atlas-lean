# NAGARERU is NP-complete

The decision problem [NAGARERU](nagareru-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NAGARERU belongs to NP](nagareru-mem-np.md), and [SAT reduces to NAGARERU](sat-dec-poly-many-one-red-nagareru.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nagareru Dec](nagareru-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NAGARERU belongs to NP](nagareru-mem-np.md)
- [SAT reduces to NAGARERU](sat-dec-poly-many-one-red-nagareru.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Iwamoto and Ide (2022).
