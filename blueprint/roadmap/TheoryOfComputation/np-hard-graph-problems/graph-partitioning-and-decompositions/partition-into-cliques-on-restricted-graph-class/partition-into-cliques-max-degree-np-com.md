# PARTITION INTO CLIQUES ON GRAPHS OF MAXIMUM DEGREE AT MOST k is NP-complete

For every natural number $k \ge 3$, the decision problem PARTITION INTO CLIQUES ON GRAPHS OF MAXIMUM DEGREE AT MOST $k$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES on graphs of maximum degree at most `k` belongs to NP for every fixed `k ≥ 3`](partition-into-cliques-max-degree-mem-np.md), and [SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most `k` for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-partition-into-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON GRAPHS OF MAXIMUM DEGREE AT MOST k as a decision problem](partition-into-cliques-max-degree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES on graphs of maximum degree at most `k` belongs to NP for every fixed `k ≥ 3`](partition-into-cliques-max-degree-mem-np.md)
- [SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most `k` for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-partition-into-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, the problem restricted here.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (degree-k graphs, PARTITION INTO CLIQUES: NP-complete).
- M. R. Cerioli, L. Faria, T. O. Ferreira, C. A. J. Martinhon, F. Protti and B. Reed, "Partition into cliques for cubic graphs: Planar case, complexity and approximation", Discrete Applied Mathematics 156(12) (2008), 2270-2278, doi:10.1016/j.dam.2007.10.015.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021.
