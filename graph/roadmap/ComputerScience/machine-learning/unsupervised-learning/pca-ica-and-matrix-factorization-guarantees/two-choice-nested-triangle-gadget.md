# Four points in a square admit exactly two nested triangles

**Lemma (Vavasis, §3, Lemma 1).** The only triangles contained in the unit square $[0,1]^2$ and containing $(0,1/2)$, $(1,1/2)$, $(1/2,1/4)$, and $(1/2,3/4)$ are the convex hulls of the following two vertex sets:

$$
\{(0,0),(0,1),(1,1/2)\},\qquad
\{(1,0),(1,1),(0,1/2)\}.
$$

## Proof

A triangle meeting both vertical sides of the square meets each in a vertex or an edge. It cannot have an edge on each side, since those edges would be parallel. If it meets both sides in vertices alone, the two required side midpoints are those vertices. Their joining segment is then a horizontal edge of the triangle, so the triangle cannot contain required points both above and below that edge.

Exactly one vertical side therefore contains an edge, and the opposite side meets the triangle only at its midpoint. If the edge runs from height $a$ to height $b$, the slice at first coordinate $1/2$ runs from $1/4+a/2$ to $1/4+b/2$. To contain both required heights $1/4$ and $3/4$ with $0\le a\le b\le 1$, the edge must run from $0$ to $1$. Either choice of side gives a triangle containing the four points.

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), §3, Lemma 1 and its proof ([arXiv v2](https://arxiv.org/pdf/0708.4149v2), pp. 6–7). <https://doi.org/10.1137/070709967>
