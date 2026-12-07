# DOMINATING SET ON BIPARTITE GRAPHS is NP-complete

The decision problem DOMINATING SET ON BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on bipartite graphs belongs to NP](dominating-set-bipartite-mem-np.md), and [SAT reduces to DOMINATING SET on bipartite graphs](sat-dec-poly-many-one-red-dominating-set-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON BIPARTITE GRAPHS as a decision problem](dominating-set-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on bipartite graphs belongs to NP](dominating-set-bipartite-mem-np.md)
- [SAT reduces to DOMINATING SET on bipartite graphs](sat-dec-poly-many-one-red-dominating-set-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. A. Bertossi, "Dominating sets for split and bipartite graphs", Information Processing Letters 19(1) (1984), 37-40, doi:10.1016/0020-0190(84)90126-1.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
