# CLUSTERING is NP-complete

The CLUSTERING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLUSTERING belongs to NP](clustering-mem-np.md), and [SAT reduces to CLUSTERING](sat-dec-poly-many-one-red-clustering.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLUSTERING as a decision problem](clustering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLUSTERING belongs to NP](clustering-mem-np.md)
- [SAT reduces to CLUSTERING](sat-dec-poly-many-one-red-clustering.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS9] CLUSTERING.
- P. Brucker, "On the complexity of clustering problems", in *Optimization and Operations Research* (R. Henn, B. Korte, and W. Oettli, eds.), Lecture Notes in Economics and Mathematical Systems 157, Springer (1978), 45-54, doi:10.1007/978-3-642-95322-4_5.
- T. F. Gonzalez, "Clustering to minimize the maximum intercluster distance", Theoretical Computer Science 38 (1985), 293-306, doi:10.1016/0304-3975(85)90224-5.
