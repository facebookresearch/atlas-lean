# DOMINATING SET ON GRAPHS OF THICKNESS AT MOST k is NP-complete

For every natural number $k \ge 1$, the decision problem DOMINATING SET ON GRAPHS OF THICKNESS AT MOST $k$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 1`](part-01/dominating-set-thickness-mem-np.md), and [SAT reduces to DOMINATING SET on graphs of thickness at most `k` for every fixed `k ≥ 1`](part-01/sat-dec-poly-many-one-red-dominating-set-18.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON GRAPHS OF THICKNESS AT MOST k as a decision problem](dominating-set-thickness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 1`](part-01/dominating-set-thickness-mem-np.md)
- [SAT reduces to DOMINATING SET on graphs of thickness at most `k` for every fixed `k ≥ 1`](part-01/sat-dec-poly-many-one-red-dominating-set-18.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, comment ("Remains NP-complete for planar graphs with maximum vertex degree 3 [...]").
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 5(1) (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 3 (the result was proved for 3-regular planar graphs, also by Kikuno and Kakuda; the "regular of degree 4" class that [GT2] also lists was a transcription error).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Section 3 (thickness-k graphs) and Table 1 (thickness-k graphs, DOMINATING SET: NP-complete, citing Garey and Johnson).
