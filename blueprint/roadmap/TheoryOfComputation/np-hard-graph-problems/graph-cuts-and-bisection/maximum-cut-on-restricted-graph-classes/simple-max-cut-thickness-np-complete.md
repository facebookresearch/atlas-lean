# MAXIMUM CUT ON GRAPHS OF THICKNESS AT MOST k is NP-complete

For every natural number $k \ge 2$, the decision problem MAXIMUM CUT ON GRAPHS OF THICKNESS AT MOST $k$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 2`](simple-max-cut-thickness-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on graphs of thickness at most `k` for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-simple-max-cut-12.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON GRAPHS OF THICKNESS AT MOST k as a decision problem](simple-max-cut-thickness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 2`](simple-max-cut-thickness-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on graphs of thickness at most `k` for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-simple-max-cut-12.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Section 3 ("SIMPLE MAX CUT becomes NP-hard for k = 2 also (even if G is such that deleting a single vertex makes it planar) [7]", where [7] is F. Barahona, "On the complexity of max cut", Report No. 186, Université Scientifique et Médicale et Institut National Polytechnique de Grenoble (1980)) and Table 1.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment ("Remains NP-complete if `w(e) = 1` for all `e ∈ E` (the SIMPLE MAX CUT problem) [...], and if, in addition, no vertex has degree exceeding 3 [Yannakakis, 1978b]").
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proc. 10th Annual ACM Symposium on Theory of Computing (1978), 253-264, doi:10.1145/800133.804355.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021.
