# Lloyd assignments can cycle at constant cost

Take the two real points $-1$ and $1$, with two clusters labeled $0$ and $1$. Both points
start in cluster $0$ and both centers start at zero. In each round, move the center of a
nonempty cluster to its centroid and leave the center of an empty cluster unchanged. Then
assign each point to a nearest center. There is a fixed deterministic tie rule, allowed
to use the current assignment, for which the assignment maps alternate forever between
sending both points to label $0$ and sending both to label $1$. Both centers stay at zero
and the $k$-means cost is $2$ at every stage.

## Depends on

- [Centroid](k-means-clustering/centroid.md)
- [Nearest-center assignment](k-means-clustering/nearest.md)
- [The k-means cost](k-means-clustering/cost.md)

## Sources

The example is derived here. The dependency pages supply the centroid, assignment and cost
conventions only.
