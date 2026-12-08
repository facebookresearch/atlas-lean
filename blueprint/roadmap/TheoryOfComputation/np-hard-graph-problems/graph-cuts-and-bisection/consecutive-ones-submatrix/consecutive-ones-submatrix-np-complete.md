# CONSECUTIVE ONES SUBMATRIX is NP-complete

The CONSECUTIVE ONES SUBMATRIX decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSECUTIVE ONES SUBMATRIX belongs to NP](consecutive-ones-submatrix-mem-np.md), and [SAT reduces to CONSECUTIVE ONES SUBMATRIX](sat-dec-poly-many-one-red-consecutive-on.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSECUTIVE ONES SUBMATRIX as a decision problem](consecutive-ones-submatrix-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSECUTIVE ONES SUBMATRIX belongs to NP](consecutive-ones-submatrix-mem-np.md)
- [SAT reduces to CONSECUTIVE ONES SUBMATRIX](sat-dec-poly-many-one-red-consecutive-on.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR14] CONSECUTIVE ONES SUBMATRIX (reference: [Booth, 1975]; transformation from HAMILTONIAN PATH).
- M. T. Hajiaghayi and Y. Ganjali, "A note on the Consecutive Ones Submatrix problem", Information Processing Letters 83 (2002), 163-166, doi:10.1016/S0020-0190(01)00325-8.
- J. Tan and L. Zhang, "The Consecutive Ones Submatrix problem for sparse matrices", Algorithmica 48 (2007), 287-299, doi:10.1007/s00453-007-0118-z.
