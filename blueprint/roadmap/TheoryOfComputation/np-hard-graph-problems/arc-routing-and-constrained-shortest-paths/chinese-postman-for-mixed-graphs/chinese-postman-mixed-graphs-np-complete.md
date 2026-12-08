# CHINESE POSTMAN FOR MIXED GRAPHS is NP-complete

The CHINESE POSTMAN FOR MIXED GRAPHS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP](chinese-postman-mixed-graphs-mem-np.md), and [SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS](sat-dec-poly-many-one-red-chinese-postma.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHINESE POSTMAN FOR MIXED GRAPHS as a decision problem](chinese-postman-mixed-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP](chinese-postman-mixed-graphs-mem-np.md)
- [SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS](sat-dec-poly-many-one-red-chinese-postma.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND25] CHINESE POSTMAN FOR MIXED GRAPHS.
- C. H. Papadimitriou, "On the complexity of edge traversing", Journal of the ACM 23 (1976), 544-554, doi:10.1145/321958.321974.
