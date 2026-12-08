# DOMINATING SET ON CHORDAL GRAPHS is NP-complete

The decision problem DOMINATING SET ON CHORDAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET for chordal graphs belongs to NP](dominating-set-chordal-graphs-mem-np.md), and [SAT reduces to DOMINATING SET for chordal graphs](sat-dec-poly-many-one-red-dominating-set-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON CHORDAL GRAPHS as a decision problem](dominating-set-chordal-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET for chordal graphs belongs to NP](dominating-set-chordal-graphs-mem-np.md)
- [SAT reduces to DOMINATING SET for chordal graphs](sat-dec-poly-many-one-red-dominating-set-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. S. Booth and J. H. Johnson, "Dominating sets in chordal graphs", SIAM Journal on Computing 11(1) (1982), 191-199, doi:10.1137/0211015.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
