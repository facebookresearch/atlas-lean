# PATHWIDTH ON DISTANCE-HEREDITARY GRAPHS is NP-complete

The decision problem PATHWIDTH ON DISTANCE-HEREDITARY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS belongs to NP](pathwidth-distance-hereditary-graphs-mem.md), and [SAT reduces to PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS](sat-dec-poly-many-one-red-pathwidth-dist.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON DISTANCE-HEREDITARY GRAPHS as a decision problem](pathwidth-distance-hereditary-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS belongs to NP](pathwidth-distance-hereditary-graphs-mem.md)
- [SAT reduces to PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS](sat-dec-poly-many-one-red-pathwidth-dist.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Kloks, H. L. Bodlaender, H. Müller, and D. Kratsch, "Computing treewidth and minimum fill-in: all you need are the minimal separators", Algorithms - ESA '93, Lecture Notes in Computer Science 726 (1993), 260-271, doi:10.1007/3-540-57273-2_61 (pathwidth is NP-complete on bipartite distance-hereditary graphs).
- I. Adler, M. M. Kanté, and O. Kwon, "Linear rank-width of distance-hereditary graphs I. A polynomial-time algorithm", Algorithmica 78 (2017), 342-377, doi:10.1007/s00453-016-0164-5, arXiv:1403.1081 (records that computing the pathwidth of distance-hereditary graphs is NP-hard).
- E. Howorka, "A characterization of distance-hereditary graphs", The Quarterly Journal of Mathematics 28 (1977), 417-420, doi:10.1093/qmath/28.4.417 (the definition).
