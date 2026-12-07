# CONNECTED DOMINATING SET on bipartite graphs is NP-complete

The CONNECTED DOMINATING SET on bipartite graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED DOMINATING SET on bipartite graphs belongs to NP](connected-dominating-set-bipartite-mem-n.md), and [SAT reduces to CONNECTED DOMINATING SET on bipartite graphs](sat-dec-poly-many-one-red-connected-domi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONNECTED DOMINATING SET on bipartite graphs as a decision problem](connected-dominating-set-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED DOMINATING SET on bipartite graphs belongs to NP](connected-dominating-set-bipartite-mem-n.md)
- [SAT reduces to CONNECTED DOMINATING SET on bipartite graphs](sat-dec-poly-many-one-red-connected-domi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Müller and A. Brandstädt, "The NP-completeness of Steiner tree and dominating set for chordal bipartite graphs", Theoretical Computer Science 53 (1987), 257-265, doi:10.1016/0304-3975(87)90067-3 (connected domination is NP-complete for chordal bipartite graphs, as recorded by T. Liu, Z. Lu and K. Xu, "Tractable connected domination for restricted bipartite graphs", Journal of Combinatorial Optimization 29 (2015), 247-256, doi:10.1007/s10878-014-9729-x).
- J. Pfaff, R. Laskar and S. T. Hedetniemi, "NP-completeness of total and connected domination and irredundance for bipartite graphs", Technical Report 428, Department of Mathematical Sciences, Clemson University (1983) (the bipartite case; the report was not available).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), CONNECTED DOMINATING SET.
