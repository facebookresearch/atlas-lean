# DOMATIC NUMBER is NP-complete for every fixed `K ≥ 3`

For every `K : ℕ` with `3 ≤ K`, the decision problem [DOMATIC NUMBER](domatic-number-fixed-kdec.md) at `K` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMATIC NUMBER belongs to NP for every fixed `K ≥ 3`](domatic-number-fixed-k-mem-np.md), and [SAT reduces to DOMATIC NUMBER for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-domatic-number-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Domatic Number Fixed KDec](domatic-number-fixed-kdec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMATIC NUMBER belongs to NP for every fixed `K ≥ 3`](domatic-number-fixed-k-mem-np.md)
- [SAT reduces to DOMATIC NUMBER for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-domatic-number-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT3], comment (Garey, Johnson, and Tarjan, 1976b).
