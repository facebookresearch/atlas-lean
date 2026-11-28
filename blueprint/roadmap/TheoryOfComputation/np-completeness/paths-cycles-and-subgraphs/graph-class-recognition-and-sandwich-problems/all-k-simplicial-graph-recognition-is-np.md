# ALL-K-SIMPLICIAL GRAPH RECOGNITION is NP-complete for every fixed `K ≥ 3`

For every `k : ℕ` with `3 ≤ k`, the decision problem [ALL-K-SIMPLICIAL GRAPH RECOGNITION](all-ksimplicial-recognition-dec.md) at `k` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `K ≥ 3`](all-ksimplicial-recognition-mem-np.md), and [SAT reduces to ALL-K-SIMPLICIAL GRAPH RECOGNITION for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-all-ksimplicia.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [All KSimplicial Recognition Dec](all-ksimplicial-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `K ≥ 3`](all-ksimplicial-recognition-mem-np.md)
- [SAT reduces to ALL-K-SIMPLICIAL GRAPH RECOGNITION for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-all-ksimplicia.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Gambette and Vialette (2007), Theorem 3.
