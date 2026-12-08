# UNORDERED TREE EDIT DISTANCE is NP-complete

The decision problem UNORDERED TREE EDIT DISTANCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNORDERED TREE EDIT DISTANCE belongs to NP](unordered-tree-edit-distance-mem-np.md), and [SAT reduces to UNORDERED TREE EDIT DISTANCE](sat-dec-poly-many-one-red-unordered-tree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNORDERED TREE EDIT DISTANCE as a decision problem](unordered-tree-edit-distance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNORDERED TREE EDIT DISTANCE belongs to NP](unordered-tree-edit-distance-mem-np.md)
- [SAT reduces to UNORDERED TREE EDIT DISTANCE](sat-dec-poly-many-one-red-unordered-tree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. Zhang, R. Statman and D. Shasha, "On the editing distance between unordered labeled trees", Information Processing Letters 42(3) (1992), 133-139, doi:10.1016/0020-0190(92)90136-J (NP-complete even for binary trees over a two-letter label alphabet).
- R. D. M. Page and G. Valiente, "An edit script for taxonomic classifications", BMC Bioinformatics 6 (2005), 208, doi:10.1186/1471-2105-6-208 (records the result for the least number of operations).
- R. Sridharamurthy, T. B. Masood, A. Kamakshidasan and V. Natarajan, "Edit distance between merge trees", IEEE Transactions on Visualization and Computer Graphics 26(3) (2020), 1518-1531, doi:10.1109/TVCG.2018.2873612, arXiv:2207.08511 (Section 2.3 and Section 3.1: the edit operations, and the edit distance as the cost of a cheapest one-to-one, ancestor-preserving mapping).
