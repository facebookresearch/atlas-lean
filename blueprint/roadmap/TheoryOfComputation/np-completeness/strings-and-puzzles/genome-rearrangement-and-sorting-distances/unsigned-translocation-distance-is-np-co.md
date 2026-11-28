# UNSIGNED TRANSLOCATION DISTANCE is NP-complete

The decision problem [UNSIGNED TRANSLOCATION DISTANCE](unsigned-translocation-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSIGNED TRANSLOCATION DISTANCE belongs to NP](unsigned-translocation-distance-mem-np.md), and [SAT reduces to UNSIGNED TRANSLOCATION DISTANCE](sat-dec-poly-many-one-red-unsigned-trans.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unsigned Translocation Distance Dec](unsigned-translocation-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSIGNED TRANSLOCATION DISTANCE belongs to NP](unsigned-translocation-distance-mem-np.md)
- [SAT reduces to UNSIGNED TRANSLOCATION DISTANCE](sat-dec-poly-many-one-red-unsigned-trans.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Zhu and Wang (2006), Theorem 3.
