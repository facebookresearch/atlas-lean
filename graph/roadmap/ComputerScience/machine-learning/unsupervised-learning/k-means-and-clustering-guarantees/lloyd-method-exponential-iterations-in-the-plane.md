# Lloyd's k-means algorithm can take exponentially many iterations in the plane

There are planar point sets and initial centers on which Lloyd's k-means algorithm needs $2^{\Omega(n)}$ iterations before it reaches a fixed point.

**Theorem (Vattani).** Lloyd's k-means method alternates between assigning each point to its nearest center and moving each center to the centroid of its assigned points. For infinitely many $n$ there are a set of $n$ points in $\mathbb R^2$, a number of clusters $k=\Theta(n)$ and initial centers such that, on this instance, no cluster ever becomes empty and no point is ever equidistant from two nearest centers, and Lloyd's method performs $2^{\Omega(n)}$ iterations before reaching a fixed point. This improves the earlier superpolynomial lower bound $2^{\Omega(\sqrt n)}$ of Arthur and Vassilvitskii, whose construction needed dimension $\Omega(\sqrt n)$, and shows that superpolynomial running time occurs already in the plane.

## Expansion

Build a recursive gadget: a configuration of points and centers that, when triggered, resets a smaller copy of itself twice, so that the number of reassignments doubles with each level. Embed $\Theta(n)$ levels in the plane with geometric scaling so that gadgets do not interfere, and verify the reassignment sequence by explicit distance computations, checking along the way that clusters stay nonempty and that assignments have no ties, so the iteration is well defined on the instance. Lloyd's monotonicity result establishes only nonincrease of the cost; termination of the constructed run follows from the explicit reassignment sequence.

## Depends on

- [One round of Lloyd's algorithm never increases the cost](../k-means-clustering/cost-lloyd-le.md)

## Proof depends on

- [One round of Lloyd's algorithm never increases the cost](../k-means-clustering/cost-lloyd-le.md)

## Sources

- A. Vattani, *k-means requires exponentially many iterations even in the plane*, Discrete and Computational Geometry 45(4) (2011), main theorem. <https://doi.org/10.1007/s00454-011-9340-1>
- D. Arthur and S. Vassilvitskii, *How slow is the k-means method?*, Proceedings of the 22nd Annual Symposium on Computational Geometry (2006), main lower bound. <https://doi.org/10.1145/1137856.1137880>
