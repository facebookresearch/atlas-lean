# The point-guard art gallery problem

Let $P$ be the closed region consisting of a simple polygonal Jordan curve in the plane and its interior. A point $q\in P$ sees a point $p\in P$ if the closed segment $[q,p]$ lies in $P$. A finite set $G\subseteq P$ guards $P$ if each $p\in P$ is seen by at least one $q\in G$. An optimal guard set is one of minimum cardinality.

The input to the art gallery decision problem is a polygon $P$ with rational vertex coordinates and an integer $k$. The answer is yes exactly when $P$ has a guard set of cardinality $k$. The guards can lie anywhere in $P$, including its boundary; the rational-coordinate restriction is on the input vertices, not on the guards.

## Depends on

- [Simple polygons](../simple-polygons.md)

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §1.1. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §1.1.
