# Constant-Factor Approximation for the Art Gallery Problem

Is there a polynomial-time algorithm and a constant $c$ such that, for every simple polygon $P$, the algorithm outputs a set of points of $P$ that together see all of $P$ and has at most $c$ times the minimum possible number of points?

**Question.** Let $P$ be a simple polygon, viewed as a closed region, with $n\ge 3$ vertices with integer coordinates written in binary. A point $x\in P$ sees $y\in P$ if the closed segment $xy$ lies in $P$. A guard set is a finite $G\subseteq P$ such that every $y\in P$ is seen by some $g\in G$, and $\mathrm{OPT}(P)$ is the least size of a guard set (point guards, placed anywhere in $P$). Is there a constant $c\ge 1$ and a deterministic algorithm running in time polynomial in the bit size of $P$ that outputs a guard set $G$, with rational coordinates of polynomial bit size, satisfying

$$
|G|\le c\cdot\mathrm{OPT}(P)?
$$

The vertex-guard variant restricts both $G$ and the optimum to vertices of $P$; Ghosh conjectured that it admits a polynomial-time constant-factor approximation. Polygons with holes are excluded, since there the problem is known to be harder to approximate.

## Depends on

- [Simple polygon](../../../heuristic-search-and-planning/robot-motion-planning/bounded-polygonal-workspaces/poly.md)
- [Chvátal's art gallery theorem](../../polygons-and-triangulations/chvatal-s-art-gallery-theorem.md)

## Proof depends on

None.

## What would settle it

An algorithm with the stated guarantee for point guards (or, for the variant, vertex guards) settles the question positively. A proof that for every constant $c$ no polynomial-time algorithm achieves ratio $c$ unless P $=$ NP (or under a comparable standard assumption) settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Ghosh gives polynomial-time $O(\log n)$-approximations for vertex and edge guards; King and Kirkpatrick improve the vertex-guard ratio to $O(\log\log\mathrm{OPT})$; Bonnet and Miltzow give a polynomial-time $O(\log\mathrm{OPT})$-approximation for point guards under mild general-position assumptions. Guarding simple polygons is APX-hard (Eidenbenz, Stamm and Widmayer), which rules out a PTAS unless P $=$ NP but not a constant factor. The exact decision problem for point guards is complete for the existential theory of the reals (see [the art gallery problem is complete for the existential theory of the reals](../../polygons-and-triangulations/the-art-gallery-problem-is-complete-for-the-existential-theory-of-the.md)).

## Sources

- S. K. Ghosh, "Approximation algorithms for art gallery problems in polygons", *Discrete Applied Mathematics* 158(6) (2010), [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0166218X09004855).
- É. Bonnet and T. Miltzow, "An approximation algorithm for the art gallery problem", SoCG 2017, [arXiv:1607.05527](https://arxiv.org/abs/1607.05527).
- J. King and D. Kirkpatrick, "Improved approximation for guarding simple galleries from the perimeter", *Discrete & Computational Geometry* 46 (2011).
- S. Eidenbenz, C. Stamm and P. Widmayer, "Inapproximability results for guarding polygons and terrains", *Algorithmica* 31 (2001).
- M. Abrahamsen, A. Adamaszek and T. Miltzow, "The art gallery problem is ∃ℝ-complete", [arXiv:1704.06969](https://arxiv.org/abs/1704.06969).
