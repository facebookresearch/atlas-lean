# DOMINATING SET for grid graphs is NP-complete

The decision problem DOMINATING SET for grid graphs belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET for grid graphs belongs to NP](dominating-set-grid-graphs-mem-np.md), and [SAT reduces to DOMINATING SET for grid graphs](sat-dec-poly-many-one-red-dominating-set.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET for grid graphs as a decision problem](dominating-set-grid-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET for grid graphs belongs to NP](dominating-set-grid-graphs-mem-np.md)
- [SAT reduces to DOMINATING SET for grid graphs](sat-dec-poly-many-one-red-dominating-set.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. N. Clark, C. J. Colbourn and D. S. Johnson, "Unit disk graphs", Discrete Mathematics 86(1-3) (1990), 165-177, doi:10.1016/0012-365X(90)90358-O.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
