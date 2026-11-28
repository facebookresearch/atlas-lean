# YAGIT is NP-complete

The decision problem [YAGIT](yagit-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [YAGIT belongs to NP](yagit-mem-np.md), and [SAT reduces to YAGIT](sat-dec-poly-many-one-red-yagit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Yagit Dec](yagit-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [YAGIT belongs to NP](yagit-mem-np.md)
- [SAT reduces to YAGIT](sat-dec-poly-many-one-red-yagit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kiatchaipipat and Ruangwises (2025), Section 2.4.
