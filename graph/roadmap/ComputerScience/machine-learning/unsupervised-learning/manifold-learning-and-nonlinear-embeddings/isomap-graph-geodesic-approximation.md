# Isomap graph distances approximate manifold geodesics

For a dense enough sample of a manifold with bounded curvature and branch separation, shortest-path distances in the $\varepsilon$-neighborhood graph approximate geodesic distances within explicit relative error, the guarantee underlying Isomap.

**Theorem (graph approximation of geodesics).** Let $M\subset\mathbb R^D$ be a compact connected smooth submanifold with intrinsic geodesic distance $d_M$. Let $r_0>0$ be its minimum radius of curvature (every unit-speed geodesic $\gamma$ of $M$ satisfies $\|\gamma''\|\le1/r_0$ as a curve in $\mathbb R^D$) and $s_0=\inf\{\|x-y\|:x,y\in M,\ d_M(x,y)\ge\pi r_0\}>0$ its minimum branch separation. Let $\mathbb X=\{x_1,\dots,x_n\}\subset M$ be $\delta$-dense (every point of $M$ is within geodesic distance $\delta$ of some $x_i$), let $0<2\delta<\varepsilon<s_0$ with $\varepsilon<\frac{\sqrt{96}}{\pi}r_0$, and let $G$ be the graph on $\mathbb X$ joining $x_i,x_j$ when $\|x_i-x_j\|\le\varepsilon$, with edge lengths $\|x_i-x_j\|$ and shortest-path distance $d_G$. Then for all $x,y\in\mathbb X$,

$$
\Big(1-\frac{\pi^2\varepsilon^2}{96\,r_0^2}\Big)d_M(x,y)\le d_G(x,y)\le\Big(1+\frac{2\delta}{\varepsilon-2\delta}\Big)d_M(x,y).
$$

Consequently, for samples from a density bounded below on $M$, if $\varepsilon\to0$ and $\delta/\varepsilon\to0$ in probability, then $d_G/d_M\to1$ uniformly over pairs of distinct sample points; this is the convergence statement underlying Isomap (classical multidimensional scaling applied to $d_G$).

## Expansion


For the upper bound, adapt the subdivision argument of Arias-Castro and Le Gouic, §3.3, proof of Proposition 1 (arXiv v2, pp. 7–8), to the intrinsic sampling radius and step size here. For distinct $x,y$, divide a minimizing geodesic of length $L=d_M(x,y)$ into $m=\lceil L/(\varepsilon-2\delta)\rceil$ equal pieces. Keep the endpoints and replace each interior division point by a sample point at intrinsic distance at most $\delta$. After omitting consecutive repetitions, the chosen points form a graph walk: each nonzero step has Euclidean length at most $L/m+2\delta\le\varepsilon$. Each interior replacement contributes at most $2\delta$ to the walk-length bound, giving $L+2\delta(m-1)\le L(1+2\delta/(\varepsilon-2\delta))$.

For the lower bound, an edge of Euclidean length $b\le\varepsilon<s_0$ has intrinsic length $\ell<\pi r_0$. The ambient and intrinsic topologies agree on a smooth submanifold (Arias-Castro and Le Gouic, §3.1, Lemma 5, arXiv v2, p. 6). With $\kappa=1/r_0$, the [short-path chord bounds](short-intrinsic-path-chord-bounds.md) give $\ell\le\pi b/2\le\pi\varepsilon/2$ and $b\ge\ell(1-\ell^2/(24r_0^2))$. Substituting the bound on $\ell$, summing over a shortest graph path, and applying the intrinsic triangle inequality gives the stated lower bound.

The two deterministic bounds give uniform ratio convergence under the stated rates. The exact intrinsic-net subdivision estimate and a covering estimate for the random-sample fill distance remain to be developed as separate supporting pages.

## Depends on

None.

## Proof depends on

- [Distance from the start of a geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/dist-left.md)
- [Chord bounds for short intrinsic paths of bounded curvature](short-intrinsic-path-chord-bounds.md)

## Sources

- J. B. Tenenbaum, V. de Silva and J. C. Langford, *A global geometric framework for nonlinear dimensionality reduction*, Science 290(5500) (2000), main text and the asymptotic convergence statement. <https://doi.org/10.1126/science.290.5500.2319>
- E. Arias-Castro and T. Le Gouic, *Unconstrained and curvature-constrained shortest-path distances and their approximation*, Discrete and Computational Geometry 62(1) (2019), approximation of geodesic distances by neighborhood-graph distances. <https://doi.org/10.1007/s00454-019-00060-7>
