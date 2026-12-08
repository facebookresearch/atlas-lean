# 2-DIMENSIONAL BANDWIDTH is NP-complete

The decision problem 2-DIMENSIONAL BANDWIDTH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [2-DIMENSIONAL BANDWIDTH belongs to NP](two-dimensional-bandwidth-mem-np.md), and [SAT reduces to 2-DIMENSIONAL BANDWIDTH](sat-dec-poly-many-one-red-two-dimensiona.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [2-DIMENSIONAL BANDWIDTH as a decision problem](two-dimensional-bandwidth-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [2-DIMENSIONAL BANDWIDTH belongs to NP](two-dimensional-bandwidth-mem-np.md)
- [SAT reduces to 2-DIMENSIONAL BANDWIDTH](sat-dec-poly-many-one-red-two-dimensiona.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Z. Miller and J. B. Orlin, "NP-completeness for minimizing maximum edge length in grid embeddings", Journal of Algorithms 6(1) (1985), 10-16, doi:10.1016/0196-6774(85)90016-1 (problem EDGE LENGTH).
- S. N. Bhatt and S. S. Cosmadakis, "The complexity of minimizing wire lengths in VLSI layouts", Information Processing Letters 25 (1987), 263-267, doi:10.1016/0020-0190(87)90173-6 (the case `K = 1`, `G` a tree).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the one-dimensional problem).
