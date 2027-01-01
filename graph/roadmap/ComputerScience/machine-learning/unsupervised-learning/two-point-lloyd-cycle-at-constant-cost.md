# A two-point Lloyd cycle at constant cost

Take the real points $x_0=-1$ and $x_1=1$ and $k=2$ clusters labeled $0$ and $1$.
Write $a_n(i)$ for the label of point $i$ and $c_n(j)$ for the center of cluster
$j$ after $n$ rounds. Start with both points in cluster $0$ and both centers at zero.

In each round, move each nonempty cluster's center to its centroid and keep each
empty cluster's center unchanged. Reassign each point to a nearest updated center.
Use the same deterministic rule in every round, replacing the point's current label
$a_n(i)$ by $1-a_n(i)$ whenever the two distances agree.

Then for every integer $n\ge 0$,

$$
c_n(0)=c_n(1)=0,
\qquad
a_n(0)=a_n(1)=n\bmod 2.
$$

The labeled assignments alternate forever with period two. For an assignment $a$
and centers $c$, let $J(a,c)=\sum_{i=0}^1 |x_i-c(a(i))|^2$ be the $k$-means cost.
At the start of each round, after updating the centers, and after reassignment,

$$
J(a_n,c_n)=J(a_n,c_{n+1})=J(a_{n+1},c_{n+1})=2.
$$

## Depends on

- [A two-label Lloyd step that switches labels on ties](lloyd-step-switching-labels-on-ties.md)
- [The k-means cost](k-means-clustering/cost.md)

## Proof depends on

- [Centroid](k-means-clustering/centroid.md)
- [Nearest-center assignment](k-means-clustering/nearest.md)

## Expansion

Check the step from each of the two constant assignments and the induction over
rounds. Verify that the fixed tie rule uses the current assignment and that the
cost is two even between the center update and reassignment.

## Sources

The example is derived here. The dependency pages supply the centroid, assignment and cost
conventions only.
