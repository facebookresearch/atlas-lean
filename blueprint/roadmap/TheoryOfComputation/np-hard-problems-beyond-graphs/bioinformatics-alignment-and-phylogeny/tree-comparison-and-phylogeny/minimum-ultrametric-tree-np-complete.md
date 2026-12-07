# MINIMUM ULTRAMETRIC TREE is NP-complete

The decision problem MINIMUM ULTRAMETRIC TREE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM ULTRAMETRIC TREE belongs to NP](minimum-ultrametric-tree-mem-np.md), and [SAT reduces to MINIMUM ULTRAMETRIC TREE](sat-dec-poly-many-one-red-minimum-ultram.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM ULTRAMETRIC TREE as a decision problem](minimum-ultrametric-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM ULTRAMETRIC TREE belongs to NP](minimum-ultrametric-tree-mem-np.md)
- [SAT reduces to MINIMUM ULTRAMETRIC TREE](sat-dec-poly-many-one-red-minimum-ultram.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Y. Wu, K.-M. Chao and C. Y. Tang, "Approximation and exact algorithms for constructing minimum ultrametric trees from distance matrices", Journal of Combinatorial Optimization 3 (1999), 199-211, doi:10.1023/A:1009885610075 (the minimum ultrametric tree problem is NP-hard, also when the distance matrix is a metric).
- M. Křivánek and J. Morávek, "NP-hard problems in hierarchical-tree clustering", Acta Informatica 23 (1986), 311-323, doi:10.1007/BF00289116.
