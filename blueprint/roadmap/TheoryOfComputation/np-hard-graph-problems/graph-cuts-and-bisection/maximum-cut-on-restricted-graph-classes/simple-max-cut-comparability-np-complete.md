# MAXIMUM CUT ON COMPARABILITY GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON COMPARABILITY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on comparability graphs belongs to NP](simple-max-cut-comparability-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on comparability graphs](sat-dec-poly-many-one-red-simple-max-cut-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON COMPARABILITY GRAPHS as a decision problem](simple-max-cut-comparability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on comparability graphs belongs to NP](simple-max-cut-comparability-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on comparability graphs](sat-dec-poly-many-one-red-simple-max-cut-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment ("Remains NP-complete if `w(e) = 1` for all `e ∈ E` (the SIMPLE MAX CUT problem)"), the problem restricted here.
- R. V. Pocai, "The complexity of SIMPLE MAX-CUT on comparability graphs", Electronic Notes in Discrete Mathematics 55 (2016), 161-164, doi:10.1016/j.endm.2016.10.040, Theorem 2.3.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021.
