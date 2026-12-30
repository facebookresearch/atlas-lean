# Membership in a polygon by signs of determinants

**Lemma (Abrahamsen, Adamaszek and Miltzow, in the proof of Theorem 4).** Let $P$ be a polygon in the sense of [the art gallery problem](the-art-gallery-problem.md) that has $n$ corners whose coordinates are rational numbers, each written with at most $B$ bits. Then some quantifier-free [formula over the reals](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md) $\mathrm{IN}_P(x, y)$, in the free variables $x$ and $y$ and of length $O(nB)$, holds exactly at the points $(x, y)$ of $P$, and such a formula can be computed from $P$ in polynomial time. One is the disjunction, over the triangles of a [triangulation](../diagonals-and-triangulations-of-a-simple-polygon.md) of $P$, of the condition that the point $p = (x, y)$ lies on an edge of the triangle or strictly to the left of each of its three edges directed counterclockwise, where $p$ is strictly to the left of the edge directed from $a$ to $b$ when $\det(b - a, p - a) > 0$, with $\det(u, w) = u_1 w_2 - u_2 w_1$.

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)
- [The problem ETR and the class $\exists\mathbb{R}$](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md)
- [Diagonals and triangulations of a simple polygon](../diagonals-and-triangulations-of-a-simple-polygon.md)

## Proof depends on

- [Triangulating a simple polygon in $O(n \log n)$ time](../triangulating-a-simple-polygon-in-o-n-log-n-time.md)

## Expansion

A good expansion adds a page stating that a point $p$ lies in the closed triangle with corners $a$, $b$ and $c$ in counterclockwise order exactly when it lies on one of the triangle's edges or the three determinants $\det(b - a, p - a)$, $\det(c - b, p - b)$ and $\det(a - c, p - c)$ are positive.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: §2, p. 8, the predicate INSIDE-POLYGON, built from a triangulation with counterclockwise triangles, and its length. <https://arxiv.org/abs/1704.06969v4>
