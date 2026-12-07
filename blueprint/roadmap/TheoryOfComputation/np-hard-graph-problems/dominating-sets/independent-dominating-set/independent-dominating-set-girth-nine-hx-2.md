# INDEPENDENT DOMINATING SET ON (C_3, \dots, C_8, H, X_{85}, K_{1,4})-FREE GRAPHS is NP-complete

The decision problem INDEPENDENT DOMINATING SET ON $(C_3, \dots, C_8, H, X_{85}, K_{1,4})$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT DOMINATING SET on the graph class gc_529 belongs to NP](independent-dominating-set-girth-nine-hx-2-2.md), and [SAT reduces to INDEPENDENT DOMINATING SET on the graph class gc_529](sat-dec-poly-many-one-red-independent-do.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT DOMINATING SET ON (C_3, \dots, C_8, H, X_{85}, K_{1,4})-FREE GRAPHS as a decision problem](independent-dominating-set-girth-nine-hx.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT DOMINATING SET on the graph class gc_529 belongs to NP](independent-dominating-set-girth-nine-hx-2-2.md)
- [SAT reduces to INDEPENDENT DOMINATING SET on the graph class gc_529](sat-dec-poly-many-one-red-independent-do.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- I. E. Zverovich and O. I. Zverovich, "Independent domination in hereditary classes", Theoretical Computer Science 352(1-3) (2006), 215-225, doi:10.1016/j.tcs.2005.10.049.
- ISGCI, Information System on Graph Classes and their Inclusions, class (C_4,C_5,C_6,C_7,C_8,H,X_85,triangle)-free ∩ K_1,4-free (gc_529, https://www.graphclasses.org/classes/gc_529.html), problem Independent dominating set; small graphs `H` and `X_85` as defined at https://www.graphclasses.org/smallgraphs.html.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET, comment: "Also NP-complete if V' is required to be both a dominating set and an independent set."
