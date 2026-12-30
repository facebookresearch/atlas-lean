# A polygon has guard sets of every size from ⌊n/3⌋ on

**Proposition.** Let $P$ be a polygon in the sense of [the art gallery problem](the-art-gallery-problem.md) that has $n$ corners, and let $g$ be an integer; say that a set guards $P$ when it is a guard set of $P$. If $g \le 0$, no set of exactly $g$ points guards $P$. If $g \ge 1$ and some set of at most $g$ points guards $P$, then some set of exactly $g$ points guards $P$. In particular, for every $g \ge \lfloor n/3 \rfloor$, and so for every $g \ge n$, some set of exactly $g$ points guards $P$.

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)

## Proof depends on

- [Chvátal's art gallery theorem](../chvatal-s-art-gallery-theorem.md)

## Expansion

A good expansion adds a page stating that a polygon, a compact set with nonempty interior, has infinitely many points, and a page stating that every set of points of $P$ that contains a guard set of $P$ guards $P$ too.

## Sources

- Derived here; the polygons and guard sets come from the page on [the art gallery problem](the-art-gallery-problem.md), while the bound $\lfloor n/3 \rfloor$ is [Chvátal's art gallery theorem](../chvatal-s-art-gallery-theorem.md). The proposition handles the instances with many guards, which M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022) (not read; unverified) and STOC 2018 (not read; unverified), read in the full version arXiv:1704.06969v4, leave aside when they bound the length of their formula by $O(n^{14} B^2)$ (§2, p. 8).
