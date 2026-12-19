# Spill everywhere on interval graphs is polynomial

For the [spill everywhere problem](the-spill-everywhere-problem.md) without holes on an interval graph, the interference graph of a basic block:

1. if $w(v) = 1$ for all $v$, a greedy algorithm that, at each point where the pressure exceeds $r$, spills the live variable whose interval ends furthest away solves the problem in polynomial time, for any $r$;
2. with arbitrary weights it is solvable in polynomial time for any $r$, as an integer linear program whose constraint matrix, with one row per point and one column per interval, has the consecutive-ones property and is therefore totally unimodular.

## Depends on

- [The spill everywhere problem](the-spill-everywhere-problem.md)

## Proof depends on

- [Totally unimodular systems have integral vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/totally-unimodular-systems-have-integral-vertices.md)

## Expansion

- Prove that a $0/1$ matrix with the consecutive-ones property in each column, such as the point-interval incidence matrix of a family of intervals, is totally unimodular (used without proof in Bouchez, Darte and Rastello, 2007, arXiv:0710.3642v1, proof of Theorem 2, citing C. Berge, *Graphs and Hypergraphs*, 1973).
- Prove that a matrix obtained from a totally unimodular matrix by appending rows of an identity matrix is totally unimodular (stated without proof in Bouchez, Darte and Rastello, 2007, arXiv:0710.3642v1, proof of Theorem 2).
- Prove that linear programs with rational data can be solved in polynomial time (used without proof in Bouchez, Darte and Rastello, 2007, arXiv:0710.3642v1, Section 3).

This page becomes ready once these prerequisites of part 2 are stated, each a proof prerequisite:

- linear programs with rational data can be solved in polynomial time (for instance by the ellipsoid method of Khachiyan, 1979).

## Sources

- F. Bouchez, A. Darte and F. Rastello, "On the complexity of spill everywhere under SSA form", *Proceedings of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers, and Tools for Embedded Systems (LCTES 2007)*, ACM, 2007, pp. 103–112, doi:10.1145/1254766.1254782, author copy with the same theorem numbering arXiv:0710.3642v1 <https://arxiv.org/abs/0710.3642>, Section 3: Theorem 1 (furthest first, after Belady's furthest-use strategy) and Theorem 2 (the totally unimodular formulation, pointed out by Gavril and Yannakakis) with their proofs.
