# CHINESE POSTMAN FOR PLANAR MIXED GRAPHS OF DEGREE AT MOST 3 is NP-complete

The decision problem CHINESE POSTMAN FOR PLANAR MIXED GRAPHS OF DEGREE AT MOST 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP for planar graphs of maximum degree 3 with equal edge lengths](chinese-postman-mixed-graphs-planar-degr-2-2.md), and [3SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS for planar graphs of maximum degree 3 with equal edge lengths](sat3-dec-poly-many-one-red-chinese-postm.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHINESE POSTMAN FOR PLANAR MIXED GRAPHS OF DEGREE AT MOST 3 as a decision problem](chinese-postman-mixed-graphs-planar-degr.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP for planar graphs of maximum degree 3 with equal edge lengths](chinese-postman-mixed-graphs-planar-degr-2-2.md)
- [3SAT reduces to CHINESE POSTMAN FOR MIXED GRAPHS for planar graphs of maximum degree 3 with equal edge lengths](sat3-dec-poly-many-one-red-chinese-postm.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND25] CHINESE POSTMAN FOR MIXED GRAPHS, comment on p. 212 ("Remains NP-complete even if all edge lengths are equal, G is planar, and the maximum vertex degree is 3").
- C. H. Papadimitriou, "On the complexity of edge traversing", Journal of the ACM 23 (1976), 544-554, doi:10.1145/321958.321974.
