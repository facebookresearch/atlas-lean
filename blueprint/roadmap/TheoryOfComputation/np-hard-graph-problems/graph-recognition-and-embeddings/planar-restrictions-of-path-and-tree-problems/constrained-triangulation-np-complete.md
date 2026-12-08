# CONSTRAINED TRIANGULATION is NP-complete

The CONSTRAINED TRIANGULATION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSTRAINED TRIANGULATION belongs to NP](constrained-triangulation-mem-np.md), and [SAT reduces to CONSTRAINED TRIANGULATION](sat-dec-poly-many-one-red-constrained-tr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSTRAINED TRIANGULATION as a decision problem](constrained-triangulation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSTRAINED TRIANGULATION belongs to NP](constrained-triangulation-mem-np.md)
- [SAT reduces to CONSTRAINED TRIANGULATION](sat-dec-poly-many-one-red-constrained-tr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND45] CONSTRAINED TRIANGULATION.
- E. L. Lloyd, "On triangulations of a set of points in the plane", Proc. 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), 228-240, doi:10.1109/SFCS.1977.21.
