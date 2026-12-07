# Unit-distance pairs from two orthogonal circles

For every integer $n\ge 1$, there is an $n$-point set $P\subseteq\mathbb R^4$ with at least

$$
2\lfloor n/2\rfloor\lceil n/2\rceil
$$

ordered pairs $(u,v)\in P\times P$ at Euclidean distance one.

## Depends on

- [Number of unit distances](../../../part-01/distinct-and-unit-distances/unit-dist-num.md), with both orientations counted here.

## Proof depends on

- A circle of positive radius has arbitrarily many distinct points.
- Euclidean squared distance is the sum of the squared coordinate differences.

## Remarks

This is the two-circle case of Lenz's construction. Take circles centered at the origin in the first and last coordinate planes, each with radius $1/\sqrt{2}$. They are disjoint because their planes meet only at the origin and neither circle contains it. Put $\lfloor n/2\rfloor$ points on the first circle and $\lceil n/2\rceil$ on the second. For a point $(x,y,0,0)$ on the first circle and a point $(0,0,z,w)$ on the second, the squared distance is $x^2+y^2+z^2+w^2=1/2+1/2=1$. Every cross pair therefore contributes two ordered unit-distance pairs. Pairs on the same circle are not needed for the bound.

## Sources

- K. J. Swanepoel, “Unit Distances and Diameters in Euclidean Spaces,” *Discrete & Computational Geometry* 41 (2009), 1–27, Section 1, <https://doi.org/10.1007/s00454-008-9082-x>. Section 1 of the [author's manuscript](https://arxiv.org/abs/0707.0213) credits the orthogonal-circle construction to Lenz; the count above uses two circles and counts ordered pairs.
