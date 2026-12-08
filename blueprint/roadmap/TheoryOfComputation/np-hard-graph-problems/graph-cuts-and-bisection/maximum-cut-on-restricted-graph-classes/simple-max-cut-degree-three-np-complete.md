# MAXIMUM CUT ON GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem MAXIMUM CUT ON GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP](simple-max-cut-degree-three-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on graphs of maximum degree 3](sat-dec-poly-many-one-red-simple-max-cut-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](simple-max-cut-degree-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP](simple-max-cut-degree-three-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on graphs of maximum degree 3](sat-dec-poly-many-one-red-simple-max-cut-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment ("Remains NP-complete if `w(e) = 1` for all `e ∈ E` (the SIMPLE MAX CUT problem) [...], and if, in addition, no vertex has degree exceeding 3").
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proc. 10th Annual ACM Symposium on Theory of Computing (1978), 253-264, doi:10.1145/800133.804355.
