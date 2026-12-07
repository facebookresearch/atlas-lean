# CLIQUE on unit 3-circular track graphs is NP-complete

The CLIQUE on unit 3-circular track graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLIQUE on unit 3-circular track graphs belongs to NP](clique-unit-three-circular-track-mem-np.md), and [SAT reduces to CLIQUE on unit 3-circular track graphs](sat-dec-poly-many-one-red-clique-unit-th.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLIQUE on unit 3-circular track graphs as a decision problem](clique-unit-three-circular-track-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLIQUE on unit 3-circular track graphs belongs to NP](clique-unit-three-circular-track-mem-np.md)
- [SAT reduces to CLIQUE on unit 3-circular track graphs](sat-dec-poly-many-one-red-clique-unit-th.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- ISGCI (Information System on Graph Classes and their Inclusions), class "unit 3-circular track" (gc_1089, https://www.graphclasses.org/classes/gc_1089.html), problem Clique: NP-complete, citing M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple interval graphs", Algorithmica 71(4) (2015), 812-836, doi:10.1007/s00453-013-9828-6 (Section 1: t-circular track graphs and their unit subclass; Theorem 10: "MAXIMUM CLIQUE is NP-complete for unit 2-interval and unit 3-track graphs"; conference version in WG 2012, Lecture Notes in Computer Science 7551, 57-68; arXiv:1201.0043).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
