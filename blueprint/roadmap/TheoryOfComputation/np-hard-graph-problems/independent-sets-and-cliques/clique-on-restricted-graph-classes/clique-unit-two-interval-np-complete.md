# CLIQUE on unit 2-interval graphs is NP-complete

The CLIQUE on unit 2-interval graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on unit 2-interval graphs belongs to NP](clique-unit-two-interval-mem-np.md), and [SAT reduces to CLIQUE on unit 2-interval graphs](sat-dec-poly-many-one-red-clique-unit-tw.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE on unit 2-interval graphs as a decision problem](clique-unit-two-interval-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on unit 2-interval graphs belongs to NP](clique-unit-two-interval-mem-np.md)
- [SAT reduces to CLIQUE on unit 2-interval graphs](sat-dec-poly-many-one-red-clique-unit-tw.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple interval graphs", Algorithmica 71 (2015), 812-836, doi:10.1007/s00453-013-9828-6, Section 5 (Theorem 10 of arXiv:1201.0043v2: MAXIMUM CLIQUE is NP-complete for unit 2-interval graphs).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
