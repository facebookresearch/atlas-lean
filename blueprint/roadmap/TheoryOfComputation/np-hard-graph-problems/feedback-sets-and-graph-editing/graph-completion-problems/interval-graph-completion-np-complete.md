# INTERVAL GRAPH COMPLETION is NP-complete

The decision problem INTERVAL GRAPH COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERVAL GRAPH COMPLETION belongs to NP](interval-graph-completion-mem-np.md), and [SAT reduces to INTERVAL GRAPH COMPLETION](sat-dec-poly-many-one-red-interval-graph-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERVAL GRAPH COMPLETION as a decision problem](interval-graph-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERVAL GRAPH COMPLETION belongs to NP](interval-graph-completion-mem-np.md)
- [SAT reduces to INTERVAL GRAPH COMPLETION](sat-dec-poly-many-one-red-interval-graph-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT35] INTERVAL GRAPH COMPLETION (credited there to unpublished work of Garey, Gavril, and Johnson).
- K. Yamaguchi, T. Araki, and T. Kashiwabara, "NP-completeness of interval graph completion from a path graph", Electronics and Communications in Japan, Part III 78(6) (1995), 95-102, doi:10.1002/ecjc.4430780610 (NP-complete already when the input graph is a path graph, that is, a vertex intersection graph of paths in a tree).
- Y. Villanger, P. Heggernes, C. Paul, and J. A. Telle, "Interval completion is fixed parameter tractable", SIAM Journal on Computing 38(5) (2009), 2007-2020, doi:10.1137/070710913 (records the problem as NP-complete, citing [GT35]).
