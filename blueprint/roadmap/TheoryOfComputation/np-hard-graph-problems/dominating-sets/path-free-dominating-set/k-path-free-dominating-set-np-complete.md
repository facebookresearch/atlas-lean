# k-PATH-FREE DOMINATING SET (directed) is NP-complete for every fixed k ≥ 2

For every natural number $k \ge 2$, k-PATH-FREE DOMINATING SET in directed graphs, with the
parameter $k$ fixed, is NP-complete: the decision problem belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Bar-Yehuda and Vishkin (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-PATH-FREE DOMINATING SET belongs to NP for every fixed `k ≥ 2`](k-path-free-dominating-set-mem-np.md), and [SAT reduces to k-PATH-FREE DOMINATING SET for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-k-path-free-do.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem k-PATH-FREE DOMINATING SET (directed)](k-path-free-dominating-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [k-PATH-FREE DOMINATING SET belongs to NP for every fixed `k ≥ 2`](k-path-free-dominating-set-mem-np.md)
- [SAT reduces to k-PATH-FREE DOMINATING SET for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-k-path-free-do.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
