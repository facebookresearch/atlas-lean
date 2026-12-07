# CLIQUE on 3-interval graphs is NP-complete

The CLIQUE on 3-interval graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on 3-interval graphs belongs to NP](clique-three-interval-mem-np.md), and [SAT reduces to CLIQUE on 3-interval graphs](sat-dec-poly-many-one-red-clique-three-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE on 3-interval graphs as a decision problem](clique-three-interval-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on 3-interval graphs belongs to NP](clique-three-interval-mem-np.md)
- [SAT reduces to CLIQUE on 3-interval graphs](sat-dec-poly-many-one-red-clique-three-i.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Butman, D. Hermelin, M. Lewenstein and D. Rawitz, "Optimization problems in multiple-interval graphs", ACM Transactions on Algorithms 6(2) (2010), Article 40, doi:10.1145/1721837.1721856 (SODA 2007, 268-277).
- recorded in M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple interval graphs", Algorithmica 71 (2015), 812-836, doi:10.1007/s00453-013-9828-6, Section 1 ("Butman et al. showed that MAXIMUM CLIQUE is NP-complete for t-interval graphs when t ≥ 3").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
