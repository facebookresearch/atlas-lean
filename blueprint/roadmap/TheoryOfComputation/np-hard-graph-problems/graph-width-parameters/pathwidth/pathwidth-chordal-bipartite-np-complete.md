# PATHWIDTH ON CHORDAL BIPARTITE GRAPHS is NP-complete

The decision problem PATHWIDTH ON CHORDAL BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP](pathwidth-chordal-bipartite-mem-np.md), and [SAT reduces to PATHWIDTH OF CHORDAL BIPARTITE GRAPHS](sat-dec-poly-many-one-red-pathwidth-chor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON CHORDAL BIPARTITE GRAPHS as a decision problem](pathwidth-chordal-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP](pathwidth-chordal-bipartite-mem-np.md)
- [SAT reduces to PATHWIDTH OF CHORDAL BIPARTITE GRAPHS](sat-dec-poly-many-one-red-pathwidth-chor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Kloks, H. Bodlaender, H. Müller and D. Kratsch, "Computing treewidth and minimum fill-in: all you need are the minimal separators", Algorithms (ESA '93), Lecture Notes in Computer Science 726 (1993), 260-271, doi:10.1007/3-540-57273-2_61.
- Wikipedia, "Pathwidth" (section "Computing path-decompositions"), which records this result.
