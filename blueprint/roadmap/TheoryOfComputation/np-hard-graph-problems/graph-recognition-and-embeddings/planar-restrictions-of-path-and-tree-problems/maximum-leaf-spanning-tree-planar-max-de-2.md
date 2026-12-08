# MAXIMUM LEAF SPANNING TREE FOR PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem MAXIMUM LEAF SPANNING TREE FOR PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4 belongs to NP](maximum-leaf-spanning-tree-planar-max-de-2-2.md), and [SAT reduces to MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-maximum-leaf-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM LEAF SPANNING TREE FOR PLANAR GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](maximum-leaf-spanning-tree-planar-max-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4 belongs to NP](maximum-leaf-spanning-tree-planar-max-de-2-2.md)
- [SAT reduces to MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-maximum-leaf-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND2] MAXIMUM LEAF SPANNING TREE, comment on p. 206 ("Remains NP-complete ... if G is planar with no degree exceeding 4".
- reference [Garey and Johnson, ——], unpublished results).
- A. Reich, "Complexity of the maximum leaf spanning tree problem on planar and regular graphs", Theoretical Computer Science 626 (2016), 134-143, doi:10.1016/j.tcs.2016.02.011, Section 1 (records the planar maximum-degree-4 case with its attribution to Garey and Johnson).
