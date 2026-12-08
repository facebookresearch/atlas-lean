# PATHWIDTH ON CIRCLE GRAPHS is NP-complete

The decision problem PATHWIDTH ON CIRCLE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF CIRCLE GRAPHS belongs to NP](pathwidth-circle-graphs-mem-np.md), and [SAT reduces to PATHWIDTH OF CIRCLE GRAPHS](sat-dec-poly-many-one-red-pathwidth-circ.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON CIRCLE GRAPHS as a decision problem](pathwidth-circle-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF CIRCLE GRAPHS belongs to NP](pathwidth-circle-graphs-mem-np.md)
- [SAT reduces to PATHWIDTH OF CIRCLE GRAPHS](sat-dec-poly-many-one-red-pathwidth-circ.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Kloks, H. L. Bodlaender, H. Müller, and D. Kratsch, "Computing treewidth and minimum fill-in: all you need are the minimal separators", Algorithms - ESA '93, Lecture Notes in Computer Science 726 (1993), 260-271, doi:10.1007/3-540-57273-2_61 (pathwidth is NP-complete on bipartite distance-hereditary graphs).
- R. Mihai and I. Todinca, "Pathwidth is NP-hard for weighted trees", Frontiers in Algorithmics (FAW 2009), Lecture Notes in Computer Science 5598 (2009), 181-195, doi:10.1007/978-3-642-02270-8_20 (records that pathwidth remains NP-hard for distance-hereditary graphs and circle graphs, and that circle graphs contain all distance-hereditary graphs).
