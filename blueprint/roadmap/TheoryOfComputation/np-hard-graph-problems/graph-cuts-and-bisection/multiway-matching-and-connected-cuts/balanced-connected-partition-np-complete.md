# BALANCED CONNECTED PARTITION is NP-complete

The decision problem BALANCED CONNECTED PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALANCED CONNECTED PARTITION belongs to NP](balanced-connected-partition-mem-np.md), and [SAT reduces to BALANCED CONNECTED PARTITION](sat-dec-poly-many-one-red-balanced-conne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BALANCED CONNECTED PARTITION as a decision problem](balanced-connected-partition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BALANCED CONNECTED PARTITION belongs to NP](balanced-connected-partition-mem-np.md)
- [SAT reduces to BALANCED CONNECTED PARTITION](sat-dec-poly-many-one-red-balanced-conne.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM BALANCED CONNECTED PARTITION.
- J. Chlebíková, "Approximating the maximally balanced connected partition problem in graphs", Information Processing Letters 60(5) (1996), 225-230, doi:10.1016/S0020-0190(96)00175-5 (NP-hard even for bipartite graphs with unit weights).
- M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3 (Theorem 2.2 with `k = 2`: deciding whether a bipartite graph on `n` vertices splits into two connected induced subgraphs of `n / 2` vertices each is NP-complete).
