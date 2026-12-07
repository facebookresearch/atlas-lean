# IRREDUNDANCE NUMBER ON BIPARTITE GRAPHS is NP-complete

The decision problem IRREDUNDANCE NUMBER ON BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [IRREDUNDANCE NUMBER on bipartite graphs belongs to NP](irredundance-number-bipartite-mem-np.md), and [SAT reduces to IRREDUNDANCE NUMBER on bipartite graphs](sat-dec-poly-many-one-red-irredundance-n.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [IRREDUNDANCE NUMBER ON BIPARTITE GRAPHS as a decision problem](irredundance-number-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [IRREDUNDANCE NUMBER on bipartite graphs belongs to NP](irredundance-number-bipartite-mem-np.md)
- [SAT reduces to IRREDUNDANCE NUMBER on bipartite graphs](sat-dec-poly-many-one-red-irredundance-n.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 2 (DOMINATING SET update: "The results for bipartite and split graphs can be extended to CONNECTED DOMINATING SET, TOTAL DOMINATING SET [...], and IRREDUNDANCE NUMBER [45,62]").
- J. Pfaff, R. Laskar and S. T. Hedetniemi, "NP-completeness of total and connected domination and irredundance for bipartite graphs", Technical Report 428, Department of Mathematical Sciences, Clemson University (1983) (the bipartite case, as cited by Johnson).
