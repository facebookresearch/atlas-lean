# The art gallery problem belongs to $\exists\mathbb{R}$

Given a simple polygon $P$ with rational vertex coordinates and an integer $k$, one can construct in polynomial time an existential sentence over the reals that is true exactly when $P$ can be guarded by $k$ points of $P$. Thus the point-guard art gallery problem belongs to $\exists\mathbb{R}$.

## Proof idea

Let $n$ be the number of vertices. By Chvátal's art gallery theorem, $\lfloor n/3\rfloor$ guards suffice. A budget $k\ge\lfloor n/3\rfloor$ therefore gives a yes-instance: extra distinct points of the polygon may be added to a guard set. A nonpositive budget cannot guard the polygon. Only when $0<k<\lfloor n/3\rfloor$ is a witness formula needed; its polynomial dependence on $k$ is then polynomial in $n$, even if the budget is given in binary.

The formula quantifies guard coordinates and auxiliary coordinates for intersections and centroids. A triangulation tests whether a witness is in $P$, and determinant signs test visibility. Checking the centroids inside $P$ replaces a universal quantifier over points of the polygon.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)
- [The complexity class $\exists\mathbb{R}$](existential-real-complexity.md)

## Proof depends on

- [Chvátal's art gallery theorem](../chvatal-s-art-gallery-theorem.md)
- [Centroid witnesses for polygon visibility](visibility-witnesses.md)
- [Triangulating a simple polygon in $O(n \log n)$ time](../triangulating-a-simple-polygon-in-o-n-log-n-time.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 13 and its proof (§3). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 4 and its proof (§2).
- J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987, [Chapter 1](https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/Art_Gallery_Chapter_1.pdf), §1.2.1, Theorem 1.1 (Chvátal's guard bound).
