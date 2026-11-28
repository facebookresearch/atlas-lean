# EXEMPLAR BREAKPOINT DISTANCE is NP-complete

The decision problem [EXEMPLAR BREAKPOINT DISTANCE](exemplar-breakpoint-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXEMPLAR BREAKPOINT DISTANCE belongs to NP](exemplar-breakpoint-distance-mem-np.md), and [SAT reduces to EXEMPLAR BREAKPOINT DISTANCE](sat-dec-poly-many-one-red-exemplar-break.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Exemplar Breakpoint Distance Dec](exemplar-breakpoint-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXEMPLAR BREAKPOINT DISTANCE belongs to NP](exemplar-breakpoint-distance-mem-np.md)
- [SAT reduces to EXEMPLAR BREAKPOINT DISTANCE](sat-dec-poly-many-one-red-exemplar-break.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Bryant (2000), Theorem 1.
