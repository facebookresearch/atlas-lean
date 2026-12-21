# Lloyd assignment stabilization with least-index tie-breaking

This node concerns the behaviour of assignments when each observation goes to
its nearest centre of smallest index and an empty cluster keeps its centre.
For the distinction between constant cost and constant assignments when ties
are unrestricted, see [Lloyd cost is eventually constant](lloyd-cost-is-eventually-constant.md).

## Expansion

The goal is to establish eventual constancy of the assignments $a_t$ under
these conventions for all positive integers $n,d,k$, all indexed observations
$x_1,\ldots,x_n\in\mathbb R^d$ and all $k$ initial centres:

$$
\exists T\in\mathbb N\;\forall t\ge T,\quad a_t=a_T.
$$

Include repeated observations, coincident centres, $k=1$ and $k\ge n$.

1. Establish that the costs measured after the centroid updates are
   nonincreasing and take only finitely many values. Account for the dependence
   of occupied centres on the assignment and the zero contribution of empty
   clusters, without resetting their centres. Deduce eventual constancy of
   the cost.
2. For equal consecutive costs, use the centroid identity to show that the
   second update fixes each occupied centre. Treat empty labels by retention.
3. Show that the least-index rule then repeats the assignment and that
   subsequent rounds preserve it.

## Depends on

- [Lloyd iteration with least-index tie-breaking](lloyd-least-index-ties.md)

## Proof depends on

- [The assignment step never increases the cost](k-means-clustering/cost-nearest-le.md)
- [The update step never increases the cost](k-means-clustering/cost-centers-le.md)
- [The cost as a sum over clusters](k-means-clustering/cost-eq-sum-clusters.md)
- [Sum of squared distances about the centroid](k-means-clustering/sum-sq-eq.md)
- [Centers of empty clusters do not affect the k-means cost](k-means-clustering/cost-congr-centers.md)

## Sources

- D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
  Cambridge University Press, fourth printing, version 7.2 (2005), §20.1,
  pp. 285–287, Algorithm 20.2 and Exercise 20.1 (not read; unverified): the fixed-point claim and
  the two conventions. The solution in §20.5, p. 291, argues by a decrease
  in distance for a reassigned point and does not address a change between
  equally near centres.
