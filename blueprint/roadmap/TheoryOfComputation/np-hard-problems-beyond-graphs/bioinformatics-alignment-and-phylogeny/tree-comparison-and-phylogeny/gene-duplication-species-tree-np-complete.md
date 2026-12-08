# GENE DUPLICATION (species tree inference) is NP-complete

The decision problem GENE DUPLICATION (species tree inference) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENE DUPLICATION (species tree inference) belongs to NP](gene-duplication-species-tree-mem-np.md), and [SAT reduces to GENE DUPLICATION (species tree inference)](sat-dec-poly-many-one-red-gene-duplicati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GENE DUPLICATION (species tree inference) as a decision problem](gene-duplication-species-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GENE DUPLICATION (species tree inference) belongs to NP](gene-duplication-species-tree-mem-np.md)
- [SAT reduces to GENE DUPLICATION (species tree inference)](sat-dec-poly-many-one-red-gene-duplicati.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Ma, M. Li, and L. Zhang, "From gene trees to species trees", SIAM Journal on Computing 30(3) (2000), 729-752, doi:10.1137/S0097539798343362.
- M. S. Bansal, O. Eulenstein, and A. Wehe, "The gene-duplication problem: near-linear time algorithms for NNI-based local searches", IEEE/ACM Transactions on Computational Biology and Bioinformatics 6(2) (2009), 221-231, doi:10.1109/TCBB.2009.7, Section 2 (the model and Problem 1) and Section 1 ("The decision version of the gene-duplication problem is NP-complete [8]").
