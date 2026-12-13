# Sharir–Smorodinsky–Tardos bound for k-sets in three dimensions

Every set of n points in general position in three-space has O(n k^{3/2}) k-sets, and for odd n it spans O(n^{5/2}) halving planes.

**Theorem (Sharir, Smorodinsky and Tardos, 2001).** There is an absolute constant $C$ such that the following holds. Let $n \ge 4$ and let $P$ be a set of $n$ points in $\mathbb{R}^3$ in general position, meaning that no four points of $P$ are coplanar. For $1 \le k \le n - 1$, a *$k$-set* of $P$ is a set $S \subseteq P$ with $|S| = k$ and $S = P \cap h$ for some open half-space $h$. The number of $k$-sets of $P$ is at most $C\, n\, k^{3/2}$. If $n$ is odd, a *halving plane* of $P$ is a plane spanned by three points of $P$ with exactly $(n - 3)/2$ points of $P$ in each of its open sides, and the number of halving planes is at most $C\, n^{5/2}$.

General position makes every spanned plane contain exactly three points of $P$; the parity condition is needed because a halving plane leaves $n - 3$ points to be split evenly.

## Expansion

Represent $k$-sets by *$j$-facets*: oriented triangles spanned by $P$ whose plane has exactly $j$ points of $P$ on its positive side. In general position, $k$-sets are counted by $(k - 1)$- and $(k - 2)$-facets up to constant factors, and halving planes are the $(n - 3)/2$-facets. The authors look at the $j$-facets incident to a point $p$ through a central projection from $p$. The resulting local configuration has an antipodality structure to which a planar crossing-lemma argument applies. They combine these local bounds with a global count of crossing pairs of $j$-facets, which improves the earlier $O(n k^{5/3})$ bound to $O(n k^{3/2})$.

Key unstated prerequisites needed before this node is ready for formalization:

- $k$-sets and $j$-facets of point sets in $\mathbb{R}^3$ and the relation between their numbers in general position
- Central projection from a point and the antipodality structure of the $j$-facets around it
- The crossing lemma for graphs drawn in the plane

## Depends on

None.

## Proof depends on

- [Crossing Number](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number.md)
- [Crossing Number bound of normalization](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number-bound-of-normalization.md)

## Sources

- M. Sharir, S. Smorodinsky and G. Tardos, "An improved bound for k-sets in three dimensions", *Discrete & Computational Geometry* 26 (2001), 195–204, [https://doi.org/10.1007/s00454-001-0005-3](https://doi.org/10.1007/s00454-001-0005-3) (main theorem).
