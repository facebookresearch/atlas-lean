# INDEPENDENT DOMINATING SET ON 2P_3-FREE GRAPHS is NP-complete

The decision problem INDEPENDENT DOMINATING SET ON $2P_3$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP](independent-dominating-set-two-p3-free-m.md), and [SAT reduces to INDEPENDENT DOMINATING SET for 2P₃-free graphs](sat-dec-poly-many-one-red-independent-do-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT DOMINATING SET ON 2P_3-FREE GRAPHS as a decision problem](independent-dominating-set-two-p3-free-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP](independent-dominating-set-two-p3-free-m.md)
- [SAT reduces to INDEPENDENT DOMINATING SET for 2P₃-free graphs](sat-dec-poly-many-one-red-independent-do-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. E. Zverovich, "Satgraphs and independent domination. Part 1", Theoretical Computer Science 352(1-3) (2006), 47-56, doi:10.1016/j.tcs.2005.08.038.
- ISGCI, Information System on Graph Classes and their Inclusions, class 2P₃-free (gc_931, https://www.graphclasses.org/classes/gc_931.html), problem Independent dominating set.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
