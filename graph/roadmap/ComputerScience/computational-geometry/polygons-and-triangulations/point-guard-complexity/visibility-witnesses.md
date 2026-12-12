# Centroid witnesses for polygon visibility

Fix a simple polygonal region $P$ with rational vertices and a finite set of points $G\subseteq P$. Take the lines containing the edges of $P$ and the lines through a guard in $G$ and a vertex of $P$, omitting coincident guard–vertex pairs. Let $X$ be the set of intersections of nonparallel pairs of these lines. Then $G$ guards $P$ if and only if it sees every point of $P$ of the form $(a+b+c)/3$ with $a,b,c\in X$. A point is seen by $G$ if at least one of its guards sees it.

## Proof idea

The lines cut the interior into convex regions on each of which visibility from any one guard is constant. Each such region contains the centroid of three of its corners. A guard that sees the region also sees its closure, and these closures cover $P$.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §3, proof of Theorem 13, “Creating a witness set”. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §2, proof of Theorem 4, “Creating a witness set”.
