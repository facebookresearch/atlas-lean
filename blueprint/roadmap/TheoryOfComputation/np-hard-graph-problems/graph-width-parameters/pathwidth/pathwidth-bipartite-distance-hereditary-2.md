# PATHWIDTH ON BIPARTITE DISTANCE-HEREDITARY GRAPHS is NP-complete

The decision problem PATHWIDTH ON BIPARTITE DISTANCE-HEREDITARY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS belongs to NP](pathwidth-bipartite-distance-hereditary-2-2.md), and [SAT reduces to PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS](sat-dec-poly-many-one-red-pathwidth-bipa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON BIPARTITE DISTANCE-HEREDITARY GRAPHS as a decision problem](pathwidth-bipartite-distance-hereditary.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS belongs to NP](pathwidth-bipartite-distance-hereditary-2-2.md)
- [SAT reduces to PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS](sat-dec-poly-many-one-red-pathwidth-bipa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Kloks, H. Bodlaender, H. Müller and D. Kratsch, "Computing treewidth and minimum fill-in: all you need are the minimal separators", Proc. 1st European Symposium on Algorithms (ESA '93), Lecture Notes in Computer Science 726, Springer (1993), 260-271, doi:10.1007/3-540-57273-2_61 (the result and its attribution are also recorded by Wikipedia, "Pathwidth": determining whether the pathwidth is at most `k` "remains NP-complete when `G` is restricted to ... bipartite distance-hereditary graphs", citing this paper; R. Mihai and I. Todinca, "Pathwidth is NP-hard for weighted trees", FAW 2009, LNCS 5598, 181-195, doi:10.1007/978-3-642-02270-8_20, also credit it with NP-hardness for distance-hereditary graphs).
- E. Howorka, "A characterization of distance-hereditary graphs", Quarterly Journal of Mathematics 28 (1977), 417-420, doi:10.1093/qmath/28.4.417 (the graph class).
