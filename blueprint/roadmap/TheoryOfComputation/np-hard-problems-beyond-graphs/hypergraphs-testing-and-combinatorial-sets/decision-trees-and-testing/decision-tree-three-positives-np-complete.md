# DECISION TREE (tests with at most three positives) is NP-complete

The decision problem DECISION TREE (tests with at most three positives) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DECISION TREE (tests with at most three positives) belongs to NP](decision-tree-three-positives-mem-np.md), and [SAT reduces to DECISION TREE (tests with at most three positives)](sat-dec-poly-many-one-red-decision-tree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DECISION TREE (tests with at most three positives) as a decision problem](decision-tree-three-positives-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DECISION TREE (tests with at most three positives) belongs to NP](decision-tree-three-positives-mem-np.md)
- [SAT reduces to DECISION TREE (tests with at most three positives)](sat-dec-poly-many-one-red-decision-tree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS15] DECISION TREE (comment: remains NP-complete even if each test is $1$ on at most three objects).
- L. Hyafil and R. L. Rivest, "Constructing optimal binary decision trees is NP-complete", Information Processing Letters 5 (1976), 15-17, doi:10.1016/0020-0190(76)90095-8.
