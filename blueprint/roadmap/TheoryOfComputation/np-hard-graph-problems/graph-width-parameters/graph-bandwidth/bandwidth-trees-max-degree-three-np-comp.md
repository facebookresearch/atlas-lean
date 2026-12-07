# BANDWIDTH ON TREES OF MAXIMUM DEGREE 3 is NP-complete

The decision problem BANDWIDTH ON TREES OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BANDWIDTH for trees of maximum degree 3 belongs to NP](bandwidth-trees-max-degree-three-mem-np.md), and [SAT reduces to BANDWIDTH for trees of maximum degree 3](sat-dec-poly-many-one-red-bandwidth-tree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BANDWIDTH ON TREES OF MAXIMUM DEGREE 3 as a decision problem](bandwidth-trees-max-degree-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BANDWIDTH for trees of maximum degree 3 belongs to NP](bandwidth-trees-max-degree-three-mem-np.md)
- [SAT reduces to BANDWIDTH for trees of maximum degree 3](sat-dec-poly-many-one-red-bandwidth-tree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (comment: remains NP-complete for trees with no vertex degree exceeding 3).
- M. R. Garey, R. L. Graham, D. S. Johnson and D. E. Knuth, "Complexity results for bandwidth minimization", SIAM Journal on Applied Mathematics 34 (1978), 477-495, doi:10.1137/0134037.
