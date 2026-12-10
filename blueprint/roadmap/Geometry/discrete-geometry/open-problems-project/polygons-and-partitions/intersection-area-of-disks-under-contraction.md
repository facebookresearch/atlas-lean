# Intersection area of disks under contraction

Fix $N\geq1$ and radii $r_i\geq0$. Let $p=(p_i)_{i=1}^N$ and $q=(q_i)_{i=1}^N$ be labeled configurations in the Euclidean plane, with $\|q_i-q_j\|\leq\|p_i-p_j\|$ for each pair of labels. Write $D(x,r)$ for the closed planar disk centered at $x$ with radius $r$. Then

$$
\operatorname{area}\!\left(\bigcap_{i=1}^N D(q_i,r_i)\right)
\geq \operatorname{area}\!\left(\bigcap_{i=1}^N D(p_i,r_i)\right).
$$

This is the area of the common intersection of **all** disks, not a sum of pairwise overlap areas. Each label keeps its own radius. The [union-area comparison](union-area-of-disks-under-contraction.md) has the reverse inequality.

## Depends on

- [Endpoint contractions of labeled centers](endpoint-contractions-of-labeled-centers.md).
- [Euclidean volume](../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md) in dimension two.

## Proof depends on

- [A four-dimensional motion of planar centers](a-four-dimensional-motion-of-planar-centers.md). Reverse the analytic contraction to expand from $q$ to $p$ in four dimensions.
- [Ball volumes under expansion in two extra dimensions](ball-volumes-under-codimension-two-expansion.md), its intersection-volume conclusion for the two flat endpoint configurations in dimension two.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §3, Corollary 1, p. 223, with the roles of the endpoints exchanged in inequality (2).
