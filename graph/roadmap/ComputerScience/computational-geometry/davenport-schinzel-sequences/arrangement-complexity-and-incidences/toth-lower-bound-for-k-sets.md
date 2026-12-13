# Tóth's lower bound for planar k-sets

For all n and k at most n over two there are n points in the plane with n e^{Omega(sqrt(log k))} k-sets, so the number of k-sets grows superlinearly in n.

**Theorem (Tóth, 2001).** There are absolute constants $c_1, c_2 > 0$ such that for all integers $n \ge 2$ and $1 \le k \le n/2$ there is a set of $n$ points in the plane, no three collinear, with at least $c_1\, n\, e^{c_2 \sqrt{\ln k}}$ $k$-sets. Here a *$k$-set* of an $n$-point set $P$ is a subset $S$ with $|S| = k$ and $S = P \cap h$ for some open half-plane $h$. In particular, for even $n$, some $n$-point sets in general position have at least $(c_1/2)\, n\, e^{c_2 \sqrt{\ln (n/2)}}$ *halving lines*: unordered pairs $\{p, q\} \subseteq P$ such that each open side of the line $pq$ contains exactly $(n - 2)/2$ points of $P$.

The source states the bound as $n e^{\Omega(\sqrt{\log k})}$; the constants $c_1, c_2$ make the quantifiers explicit. For $k = 1$ the bound only asks for $c_1 n$ one-element $k$-sets, which points in convex position provide.

## Expansion

*Core construction.* Tóth builds point sets with many halving lines recursively. Each point of an outer configuration is replaced by a tiny, suitably flattened affine copy of an inner configuration, arranged so that halving lines of the outer configuration combine with halving lines of the inner copies. Iterating with parameters chosen as functions of the target size multiplies the number of halving lines per point by a growing factor at each level. This gives $m e^{c\sqrt{\ln m}}$ halving lines on $m$ points for the sizes the recursion produces, and the monotonicity below passes to all even sizes in between.

*From halving lines to $k$-sets (padding).* Take $\lfloor n/2k \rfloor$ copies of a $2k$-point set with many halving lines and flatten each copy by an affine map, which preserves halving lines, so that all its connecting lines are nearly parallel to a tangent of a fixed strictly convex curve. Place the copies, and the remaining $n - 2k\lfloor n/2k \rfloor$ points, along the curve. Then each halving line of a copy has the other copies on one side. It therefore has exactly $k - 1$ points on its other side and yields a $(k - 1)$-edge, hence a $k$-set. This gives at least $\lfloor n/2k \rfloor$ times the halving-line count of $2k$ points. Halving-line counts are monotone in the even size: adding far-away antipodal pairs of points in a generic direction splits every pair evenly.

Key unstated prerequisites needed before this node is ready for formalization:

- $k$-sets, $(k - 1)$-edges and halving lines of planar point sets, the identity between the numbers of $k$-sets and $(k - 1)$-edges, and its consequence that for $k = n/2$ each halving line gives two $(k - 1)$-edges
- Affine maps preserve the side relations of points and lines, hence $k$-sets and halving lines
- Tóth's recursive substitution construction and its parameter choice
- The padding argument that turns halving-line constructions into $k$-set constructions for all $n \ge 2k$

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Tóth, "Point sets with many k-sets", *Discrete & Computational Geometry* 26 (2001), 187–194, [https://doi.org/10.1007/s004540010022](https://doi.org/10.1007/s004540010022) (main theorem).
