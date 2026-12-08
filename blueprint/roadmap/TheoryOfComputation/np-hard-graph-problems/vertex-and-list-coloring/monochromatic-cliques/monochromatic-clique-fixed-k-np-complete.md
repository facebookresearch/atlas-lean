# MONOCHROMATIC K_k is NP-complete for every fixed k ≥ 4

For every natural number $k$ with $4 \le k$, the decision problem MONOCHROMATIC K_k with that
parameter is NP-complete: it belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT6], comment (Burr, 1976); Burr (1990).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MONOCHROMATIC K_k belongs to NP for every fixed `k ≥ 4`](monochromatic-clique-fixed-k-mem-np.md), and [SAT reduces to MONOCHROMATIC K_k for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-monochromatic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MONOCHROMATIC K_k](monochromatic-clique-fixed-kdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MONOCHROMATIC K_k belongs to NP for every fixed `k ≥ 4`](monochromatic-clique-fixed-k-mem-np.md)
- [SAT reduces to MONOCHROMATIC K_k for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-monochromatic.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
