# The art gallery problem belongs to $\exists\mathbb{R}$

Given a simple polygon $P$ with rational vertex coordinates and an integer $k$, one can construct in polynomial time an existential sentence over the reals that is true exactly when $P$ can be guarded by $k$ points of $P$. Thus the point-guard art gallery problem belongs to $\exists\mathbb{R}$.

## Proof idea

The formula quantifies guard coordinates and auxiliary coordinates for intersections and centroids. A triangulation tests whether a witness is in $P$, and determinant signs test visibility. Checking the centroids inside $P$ replaces a universal quantifier over points of the polygon.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)
- [The complexity class $\exists\mathbb{R}$](existential-real-complexity.md)

## Proof depends on

- [Centroid witnesses for polygon visibility](visibility-witnesses.md)
- [Triangulating a simple polygon in $O(n \log n)$ time](../triangulating-a-simple-polygon-in-o-n-log-n-time.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 13 and its proof (§3). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 4 and its proof (§2).
