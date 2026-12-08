# MINIMUM K-CONNECTED SUBGRAPH for fixed K ≥ 2 is NP-complete

For every natural number $K$ with $2 \le K$, the decision problem MINIMUM K-CONNECTED SUBGRAPH
for fixed K ≥ 2 with that parameter is NP-complete: it belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT31], comment (Chung and Graham, 1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM K-CONNECTED SUBGRAPH belongs to NP for every fixed `K ≥ 2`](minimum-kconnected-subgraph-fixed-k-mem.md), and [SAT reduces to MINIMUM K-CONNECTED SUBGRAPH for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-minimum-kconne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM K-CONNECTED SUBGRAPH for a fixed K](minimum-kconnected-subgraph-fixed-kdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM K-CONNECTED SUBGRAPH belongs to NP for every fixed `K ≥ 2`](minimum-kconnected-subgraph-fixed-k-mem.md)
- [SAT reduces to MINIMUM K-CONNECTED SUBGRAPH for every fixed `K ≥ 2`](sat-dec-poly-many-one-red-minimum-kconne.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
