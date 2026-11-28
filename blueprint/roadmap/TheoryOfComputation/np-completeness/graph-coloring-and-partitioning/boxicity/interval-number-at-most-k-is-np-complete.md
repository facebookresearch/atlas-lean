# INTERVAL NUMBER AT MOST K is NP-complete for every fixed `K ≥ 2`

For every `t : ℕ` with `2 ≤ t`, the decision problem [INTERVAL NUMBER AT MOST K](interval-number-at-most-kdec.md) at `t` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERVAL NUMBER AT MOST K belongs to NP for every fixed `K ≥ 2`](interval-number-at-most-k-mem-np.md), and [SAT reduces to INTERVAL NUMBER AT MOST K for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-interval-numbe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Interval Number At Most KDec](interval-number-at-most-kdec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERVAL NUMBER AT MOST K belongs to NP for every fixed `K ≥ 2`](interval-number-at-most-k-mem-np.md)
- [SAT reduces to INTERVAL NUMBER AT MOST K for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-interval-numbe.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- West and Shmoys (1984).
