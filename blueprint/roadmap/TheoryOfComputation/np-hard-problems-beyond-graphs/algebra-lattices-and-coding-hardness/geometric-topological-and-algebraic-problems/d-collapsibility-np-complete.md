# d-COLLAPSIBILITY is NP-complete

For every fixed natural number $d \ge 4$, the decision problem d-COLLAPSIBILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`](d-collapsibility-mem-np.md), and [SAT reduces to d-COLLAPSIBILITY for every fixed `d ≥ 4`](sat-dec-poly-many-one-red-d-collapsibili.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [D Collapsibility Dec](d-collapsibility-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`](d-collapsibility-mem-np.md)
- [SAT reduces to d-COLLAPSIBILITY for every fixed `d ≥ 4`](sat-dec-poly-many-one-red-d-collapsibili.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Tancer, "d-collapsibility is NP-complete for d ≥ 4", Chicago Journal of Theoretical Computer Science 2010, Article 3, doi:10.4086/cjtcs.2010.003 (Theorem 1.1(ii)).
