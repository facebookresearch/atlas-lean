# TBR DISTANCE is NP-complete

The decision problem [TBR DISTANCE](tbr-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TBR DISTANCE belongs to NP](tbr-distance-mem-np.md), and [SAT reduces to TBR DISTANCE](sat-dec-poly-many-one-red-tbr-distance.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tbr Distance Dec](tbr-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TBR DISTANCE belongs to NP](tbr-distance-mem-np.md)
- [SAT reduces to TBR DISTANCE](sat-dec-poly-many-one-red-tbr-distance.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Allen and Steel (2001), Theorem 2.13 and Section 3; Hein, Jiang, Wang and Zhang (1996), Theorem 8.
