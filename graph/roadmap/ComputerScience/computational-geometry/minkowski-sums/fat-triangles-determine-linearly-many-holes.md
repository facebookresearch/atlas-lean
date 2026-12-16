# Fat triangles determine linearly many holes

For fixed δ > 0, the union of n triangles whose angles are all at least δ leaves only O(n) complementary regions, while its boundary consists of O(n log log n) straight segments; the boundary bound becomes linear for triangles of comparable size and for infinite wedges.

**Theorem (Matoušek, Pach, Sharir, Sifrony and Welzl, 1994).** Fix $\delta$ with $0 < \delta \le \pi/3$. A closed nondegenerate triangle in the plane is *$\delta$-fat* if each of its three angles is at least $\delta$. There are constants $C_\delta$ and $C'_\delta$, depending only on $\delta$, such that for every $n \ge 1$ and every family of $n$ $\delta$-fat triangles with union $F$:

(i) the complement $\mathbb{R}^2 \setminus F$ has at most $C_\delta\, n$ connected components; in particular $F$ has at most $C_\delta\, n$ *holes* (bounded components of the complement);

(ii) the boundary of $F$ is the union of at most $C'_\delta\, n \log\log(n+3)$ line segments.

Statement (i) counts components of the complement and statement (ii) counts boundary segments; these are different quantities, and the linear bound is asserted only for the first. The source also shows that the boundary complexity is $O(n)$ when all triangles have roughly the same size, and when they are replaced by infinite $\delta$-fat wedges. Fat triangles do not form a family of pseudodisks (the boundaries of two equilateral triangles can cross six times), so the linear union bound for pseudodisks does not apply to them directly.

## Expansion

A proof must bound the complementary components and the boundary segments separately. The components are faces of the arrangement of the $3n$ triangle edges that lie outside all triangles; the task is to charge each of them to one of $O(n)$ features, using fatness to rule out many small free regions wedged between few triangles. The source first establishes the linear behaviour for infinite $\delta$-fat wedges and for triangles of comparable size, where a constant number of directions and a packing argument suffice.

For the boundary in general, triangles of very different sizes interact, and the source organizes the analysis by size classes, treating the interaction between classes recursively; the recursion over scales is what produces the $\log\log n$ factor. The logarithm is clipped to $\log\log(n+3)$ so that the bound is meaningful for every $n \ge 1$.

Key unstated prerequisites needed before this node is ready for formalization:

- Unions of planar regions: boundary complexity versus number of complementary components
- Fat triangles and fat wedges; covering a fat triangle by a bounded number of wedges in few directions
- Euler's formula for arrangements of segments, and packing arguments for objects of comparable size

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Matoušek, J. Pach, M. Sharir, S. Sifrony and E. Welzl, "Fat triangles determine linearly many holes", *SIAM Journal on Computing* 23(1) (1994), 154–169, [https://doi.org/10.1137/s009753979018330x](https://doi.org/10.1137/s009753979018330x) (main theorems, stated in the abstract).
