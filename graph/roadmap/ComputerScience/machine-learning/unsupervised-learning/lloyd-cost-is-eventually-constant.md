# Lloyd cost is eventually constant

Let $x_i$ ($i \in I$, with $I$ finite) be points in a real inner product space, and let $k$
be the number of clusters. The $k$-means cost is the sum of the squared distances from the
points to their assigned centers. Start from any assignment and centers. In each round, update
the center of each nonempty cluster to the centroid of its assigned points and choose any
center for each empty cluster. Then reassign each point to any nearest updated center. The
choices for empty clusters and for ties may vary from round to round.

Along every such run, the cost never increases in either step and takes only finitely many
values. From some round onward, all center updates and reassignments leave the cost unchanged.
If there are no points the cost is zero; if there are points but $k = 0$ there is no assignment.

The [zero-reset version](k-means-clustering/exists-cost-const.md) fixes the center of every
empty cluster at zero on each update. For the separate question of assignment stabilization, see
[Lloyd assignments can cycle at constant cost](lloyd-assignments-can-cycle-at-constant-cost.md).

## Depends on

- [Centroid](k-means-clustering/centroid.md)
- [Nearest-center assignment](k-means-clustering/nearest.md)
- [The k-means cost](k-means-clustering/cost.md)

## Proof depends on

- [Centers of empty clusters do not affect the k-means cost](k-means-clustering/cost-congr-centers.md)
- [The update step never increases the cost](k-means-clustering/cost-centers-le.md)
- [The assignment step never increases the cost](k-means-clustering/cost-nearest-le.md)

## Sources

The arbitrary-policy stabilization result is derived here. The inherited credit concerns
Lloyd's steps and their standard cost inequality, not the stabilization claim:

- A. Blum, J. Hopcroft and R. Kannan, *Foundations of Data Science* (2014 course draft): Lloyd's $k$-means algorithm and the fact that neither step increases the cost (p. 260 of that draft). <http://www.cs.cornell.edu/courses/cs4850/2014sp/book.pdf>
