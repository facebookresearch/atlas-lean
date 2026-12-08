# L(2,1)-LABELING WITH FIXED SPAN K is NP-complete for every fixed K ≥ 4

For every natural number $K \ge 4$, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether its vertices can be labeled with $\{0, \dots, K\}$ so that adjacent vertices get labels at least $2$ apart and distinct vertices with a common neighbor get different labels.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [L(2,1)-LABELING WITH FIXED SPAN `K` belongs to NP for every fixed `K ≥ 4`](l21-labeling-fixed-span-mem-np.md), and [SAT reduces to L(2,1)-LABELING WITH FIXED SPAN `K` for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-l21-labeling-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [L(2,1)-LABELING WITH FIXED SPAN K as a decision problem](l21-labeling-fixed-span-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [L(2,1)-LABELING WITH FIXED SPAN `K` belongs to NP for every fixed `K ≥ 4`](l21-labeling-fixed-span-mem-np.md)
- [SAT reduces to L(2,1)-LABELING WITH FIXED SPAN `K` for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-l21-labeling-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Fiala, T. Kloks and J. Kratochvíl, "Fixed-parameter complexity of λ-labelings", Discrete Applied Mathematics 113 (2001), 59-72, doi:10.1016/S0166-218X(00)00387-5.
