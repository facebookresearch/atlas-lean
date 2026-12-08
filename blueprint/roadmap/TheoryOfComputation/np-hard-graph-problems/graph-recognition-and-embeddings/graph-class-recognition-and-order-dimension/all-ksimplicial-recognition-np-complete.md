# ALL-k-SIMPLICIAL GRAPH RECOGNITION is NP-complete

For every natural number $k \ge 3$, the decision problem ALL-k-SIMPLICIAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `K ≥ 3`](part-01/all-ksimplicial-recognition-mem-np.md), and [SAT reduces to ALL-K-SIMPLICIAL GRAPH RECOGNITION for every fixed `K ≥ 3`](part-01/sat-dec-poly-many-one-red-all-ksimplicia.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [All KSimplicial Recognition Dec](all-ksimplicial-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `K ≥ 3`](part-01/all-ksimplicial-recognition-mem-np.md)
- [SAT reduces to ALL-K-SIMPLICIAL GRAPH RECOGNITION for every fixed `K ≥ 3`](part-01/sat-dec-poly-many-one-red-all-ksimplicia.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Gambette and S. Vialette, "On restrictions of balanced 2-interval graphs", Graph-Theoretic Concepts in Computer Science (WG 2007), Lecture Notes in Computer Science 4769 (2007), 55-65, doi:10.1007/978-3-540-74839-7_6, Theorem 3 (arXiv:0704.1571).
