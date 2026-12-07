# DOMINATING SET on circle graphs is NP-complete

The decision problem DOMINATING SET on circle graphs belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on circle graphs belongs to NP](dominating-set-circle-graph-mem-np.md), and [SAT reduces to DOMINATING SET on circle graphs](sat-dec-poly-many-one-red-dominating-set.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET on circle graphs as a decision problem](dominating-set-circle-graph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on circle graphs belongs to NP](dominating-set-circle-graph-mem-np.md)
- [SAT reduces to DOMINATING SET on circle graphs](sat-dec-poly-many-one-red-dominating-set.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. M. Keil, "The complexity of domination problems in circle graphs", Discrete Applied Mathematics 42(1) (1993), 51-63, doi:10.1016/0166-218X(93)90178-Q.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
