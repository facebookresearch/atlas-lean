# Random projections of smooth manifolds

A random linear projection of a compact $K$-dimensional manifold of bounded condition number into a sufficiently large number $M$ of dimensions, of order $K\log N/\varepsilon^2$ at fixed confidence, preserves all pairwise Euclidean and geodesic distances within $1\pm\varepsilon$.

**Theorem (Baraniuk–Wakin).** Let $\mathcal M\subset\mathbb R^N$ be a compact $K$-dimensional Riemannian submanifold with condition number $1/\tau$, volume $V$ and geodesic covering regularity $R$. Fix $0<\varepsilon<1$ and $0<\rho<1$, and set $\rho'=\min\{\rho,1/2\}$. There is an absolute constant $C$ such that, if the target dimension $M$ satisfies

$$
C\,\frac{K\log\max\{e,\,NVR\tau^{-1}\varepsilon^{-1}\}\,\log(1/\rho')}{\varepsilon^2}\le M\le N,
$$

and $\Phi$ is a random orthoprojector from $\mathbb R^N$ to $\mathbb R^M$, then with probability at least $1-\rho'\ge1-\rho$, for all $x,y\in\mathcal M$,

$$
(1-\varepsilon)\sqrt{\frac MN}\le\frac{\|\Phi x-\Phi y\|_2}{\|x-y\|_2}\le(1+\varepsilon)\sqrt{\frac MN}\qquad(x\ne y),
$$

and the same two-sided bound holds for the ratio of the geodesic distance on the image $\Phi\mathcal M$ to the geodesic distance on $\mathcal M$. The lower bound on $M$ is a sufficient condition chosen as in the source; a dimension below it carries no guarantee (for instance no linear map to $\mathbb R^1$ is injective on a circle).

## Expansion

Cover the manifold by a finite set of anchor points and tangent planes at a scale determined by $\tau$ and $\varepsilon$, with cardinality bounded through $V$, $R$ and $K$. Apply the Johnson–Lindenstrauss lemma, with the stated $M$, to the anchors and to bases of the tangent planes, so that pairwise distances of anchors and all tangent vectors are preserved up to $1\pm\varepsilon$ after multiplying projected lengths by $\sqrt{N/M}$. Extend to arbitrary pairs: nearby pairs by tangent-plane approximation using the condition number, distant pairs by anchors. Geodesic distances follow by integrating preserved tangent lengths along curves on $\mathcal M$ and on its image.

## Depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Proof depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Sources

- R. G. Baraniuk and M. B. Wakin, *Random projections of smooth manifolds*, Foundations of Computational Mathematics 9(1) (2009), Theorem 3.1. <https://doi.org/10.1007/s10208-007-9011-z>
- K. L. Clarkson, *Tighter bounds for random projections of manifolds*, Proceedings of the 24th Annual Symposium on Computational Geometry (2008), related bound with different geometric parameters. <https://doi.org/10.1145/1377676.1377685>
