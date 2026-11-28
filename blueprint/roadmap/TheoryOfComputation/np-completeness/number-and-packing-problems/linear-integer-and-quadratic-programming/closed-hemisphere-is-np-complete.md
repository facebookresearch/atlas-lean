# CLOSED HEMISPHERE is NP-complete

The decision problem [CLOSED HEMISPHERE](closed-hemisphere-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLOSED HEMISPHERE belongs to NP](closed-hemisphere-mem-np.md), and [SAT reduces to CLOSED HEMISPHERE](sat-dec-poly-many-one-red-closed-hemisph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Closed Hemisphere Dec](closed-hemisphere-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLOSED HEMISPHERE belongs to NP](closed-hemisphere-mem-np.md)
- [SAT reduces to CLOSED HEMISPHERE](sat-dec-poly-many-one-red-closed-hemisph.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP6], comment; Johnson and Preparata (1978).
