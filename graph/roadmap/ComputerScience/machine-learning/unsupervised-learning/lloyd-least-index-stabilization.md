# Lloyd assignments stabilize with least-index tie-breaking

For positive integers $n,d,k$, take any indexed observations $x_1,\ldots,x_n$
in $\mathbb R^d$ and any $k$ initial centres. When Lloyd's iteration assigns
each observation to the nearest centre of smallest index and leaves an empty
cluster's centre in place, the assignments $a_t$ eventually stop changing:

$$
\exists T\in\mathbb N\;\forall t\ge T,\quad a_t=a_T.
$$

This includes repeated observations, coincident centres, $k=1$ and $k\ge n$.
For the distinction between constant cost and constant assignments when ties
are unrestricted, see [Lloyd cost is eventually constant](lloyd-cost-is-eventually-constant.md).

## Expansion

By [Lloyd cost is eventually constant](lloyd-cost-is-eventually-constant.md),
the costs measured after each centroid update are eventually constant, since
neither step increases the cost under these conventions. It remains to treat
the equality case:

1. For consecutive assignments of equal cost measured after their respective
   centroid updates, establish that the second update leaves all centres fixed.
   Treat occupied and empty labels separately.
2. Establish that the next assignment then repeats the second one under the
   least-index rule, and that subsequent rounds preserve it.

## Depends on

- [Lloyd iteration with least-index tie-breaking](lloyd-least-index-ties.md)

## Proof depends on

- [Lloyd cost is eventually constant](lloyd-cost-is-eventually-constant.md)
- [The assignment step never increases the cost](k-means-clustering/cost-nearest-le.md)
- [The cost as a sum over clusters](k-means-clustering/cost-eq-sum-clusters.md)
- [Sum of squared distances about the centroid](k-means-clustering/sum-sq-eq.md)
- [Centers of empty clusters do not affect the k-means cost](k-means-clustering/cost-congr-centers.md)

## Sources

- D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
  Cambridge University Press, fourth printing, version 7.2 (2005), §20.1,
  pp. 285–287, Algorithm 20.2 and Exercise 20.1: the fixed-point claim and
  the two conventions. The solution in §20.5, p. 291, argues by a decrease
  in distance for a reassigned point and does not address a change between
  equally near centres.
