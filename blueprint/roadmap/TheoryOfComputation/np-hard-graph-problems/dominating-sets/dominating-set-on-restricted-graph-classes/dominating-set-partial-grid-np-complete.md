# DOMINATING SET ON PARTIAL GRID GRAPHS is NP-complete

The decision problem DOMINATING SET ON PARTIAL GRID GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on partial grid graphs belongs to NP](dominating-set-partial-grid-mem-np.md), and [3SAT reduces to DOMINATING SET on partial grid graphs](sat3-dec-poly-many-one-red-dominating-se.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON PARTIAL GRID GRAPHS as a decision problem](dominating-set-partial-grid-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on partial grid graphs belongs to NP](dominating-set-partial-grid-mem-np.md)
- [3SAT reduces to DOMINATING SET on partial grid graphs](sat3-dec-poly-many-one-red-dominating-se.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
- B. N. Clark, C. J. Colbourn and D. S. Johnson, "Unit disk graphs", Discrete Mathematics 86 (1990), 165-177, doi:10.1016/0012-365X(90)90358-O (DOMINATING SET on grid graphs).
- M. de Berg, H. L. Bodlaender, S. Kisfaludi-Bak, D. Marx and T. C. van der Zanden, "A framework for exponential-time-hypothesis-tight algorithms and lower bounds in geometric intersection graphs", SIAM Journal on Computing 49 (2020), 1291-1331, doi:10.1137/20M1320870, arXiv:1803.10633, Theorem 32 (a reduction from 3-SAT to DOMINATING SET on induced grid graphs).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_440` (partial grid), problem Domination: NP-complete (on grid graphs, Clark, Colbourn and Johnson 1990).
