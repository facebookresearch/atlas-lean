# MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, K = |V|/2) is NP-complete

The decision problem MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, K = |V|/2)
is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: Garey and Johnson (1979), [GT55], comment, which states this restriction for a partition of
the edges into classes; Itai, Rodeh and Tanimoto (1978), Section 2, whose related formulation lets
one edge occur in several conflict pairs rather than in one class; Itai and Rodeh (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE CHOICE MATCHING belongs to NP for bipartite graphs, classes of at most 2 edges and `K = |V|/2`](multiple-choice-matching-bipartite-mem-n.md), and [SAT reduces to MULTIPLE CHOICE MATCHING for bipartite graphs, classes of at most 2 edges and `K = |V|/2`](sat-dec-poly-many-one-red-multiple-choic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, K = |V|/2)](multiple-choice-matching-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE CHOICE MATCHING belongs to NP for bipartite graphs, classes of at most 2 edges and `K = |V|/2`](multiple-choice-matching-bipartite-mem-n.md)
- [SAT reduces to MULTIPLE CHOICE MATCHING for bipartite graphs, classes of at most 2 edges and `K = |V|/2`](sat-dec-poly-many-one-red-multiple-choic.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
