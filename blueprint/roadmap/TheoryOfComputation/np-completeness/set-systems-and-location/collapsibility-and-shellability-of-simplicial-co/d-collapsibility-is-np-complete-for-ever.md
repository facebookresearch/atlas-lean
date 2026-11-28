# d-COLLAPSIBILITY is NP-complete for every fixed `d ≥ 4`

For every `d : ℕ` with `4 ≤ d`, the decision problem [d-COLLAPSIBILITY](d-collapsibility-dec.md) at `d` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`](d-collapsibility-mem-np.md), and [SAT reduces to d-COLLAPSIBILITY for every fixed `d ≥ 4`](sat-dec-poly-many-one-red-d-collapsibili.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [D Collapsibility Dec](d-collapsibility-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`](d-collapsibility-mem-np.md)
- [SAT reduces to d-COLLAPSIBILITY for every fixed `d ≥ 4`](sat-dec-poly-many-one-red-d-collapsibili.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Tancer (2010), Theorem 1.1(ii).
