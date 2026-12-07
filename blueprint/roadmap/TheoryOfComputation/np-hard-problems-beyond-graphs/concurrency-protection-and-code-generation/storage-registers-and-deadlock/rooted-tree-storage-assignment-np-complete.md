# ROOTED TREE STORAGE ASSIGNMENT is NP-complete

The decision problem ROOTED TREE STORAGE ASSIGNMENT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROOTED TREE STORAGE ASSIGNMENT belongs to NP](rooted-tree-storage-assignment-mem-np.md), and [SAT reduces to ROOTED TREE STORAGE ASSIGNMENT](sat-dec-poly-many-one-red-rooted-tree-st.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROOTED TREE STORAGE ASSIGNMENT as a decision problem](rooted-tree-storage-assignment-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROOTED TREE STORAGE ASSIGNMENT belongs to NP](rooted-tree-storage-assignment-mem-np.md)
- [SAT reduces to ROOTED TREE STORAGE ASSIGNMENT](sat-dec-poly-many-one-red-rooted-tree-st.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR5] ROOTED TREE STORAGE ASSIGNMENT (p. 227; transformation from ROOTED TREE ARRANGEMENT).
- F. Gavril, "Some NP-complete problems on graphs", Proceedings of the 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore (1977), 91-95.
