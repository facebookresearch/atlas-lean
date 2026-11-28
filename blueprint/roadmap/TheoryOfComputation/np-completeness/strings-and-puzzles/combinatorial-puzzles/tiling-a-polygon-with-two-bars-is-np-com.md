# TILING A POLYGON WITH TWO BARS is NP-complete

For every fixed `m ≥ 2` and `k ≥ 3`, TILING A POLYGON WITH TWO BARS with those bar lengths is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TILING A POLYGON WITH TWO BARS belongs to NP for every fixed `m ≥ 2` and `k ≥ 3`](two-bar-tiling-mem-np.md), and [SAT reduces to TILING A POLYGON WITH TWO BARS for every fixed `m ≥ 2` and `k ≥ 3`](sat-dec-poly-many-one-red-two-bar-tiling.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Bar Tiling Dec](two-bar-tiling-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TILING A POLYGON WITH TWO BARS belongs to NP for every fixed `m ≥ 2` and `k ≥ 3`](two-bar-tiling-mem-np.md)
- [SAT reduces to TILING A POLYGON WITH TWO BARS for every fixed `m ≥ 2` and `k ≥ 3`](sat-dec-poly-many-one-red-two-bar-tiling.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Beauquier, Nivat, Rémila and Robson (1995); Horiyama, Ito, Nakatsuka, Suzuki and Uehara (2017), Theorem 3.
