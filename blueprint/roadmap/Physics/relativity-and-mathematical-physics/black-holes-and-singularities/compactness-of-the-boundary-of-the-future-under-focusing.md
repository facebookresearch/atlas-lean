# Compactness of the boundary of the future under focusing

**Theorem.** In a globally hyperbolic spacetime, let $S$ be a compact spacelike submanifold of codimension two. If every future-directed null geodesic orthogonal to $S$ is defined up to a common affine parameter $a$ and has a focal point of $S$ no later than $a$, then the boundary $\partial J^{+}(S)$ of the causal future of $S$ is swept out by these geodesics up to parameter $a$, and it is compact.

Setting. $(M, g, T)$ is a [globally hyperbolic](../lorentzian-geometry-and-causal-structure/global-hyperbolicity.md) [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n \ge 3$, with $J^{+}$ as on [causal curves and causal futures](../lorentzian-geometry-and-causal-structure/causal-curves-and-causal-futures.md). Let $S \subseteq M$ be a compact embedded smooth spacelike submanifold of dimension $n - 2$ without boundary, and let $N^{+}S$ be its normalized future null normal bundle, as on [closed trapped surface](closed-trapped-surface.md): the future-directed null vectors $k$ normal to $S$ at some $q \in S$ with $-g(k, T_q) = 1$, a compact two-sheeted covering of $S$. For $k \in N^{+}S$ at $q$ write $\gamma_k(\lambda) = \exp_q(\lambda k)$ for the affinely parametrized [null geodesic](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md) orthogonal to $S$ with $\gamma_k(0) = q$; every future-directed null geodesic orthogonal to $S$ at $q$ is an affine reparametrization of $\gamma_k$ for one of the two $k$ over $q$. Focal points of $S$ along these geodesics are as on [focal points of a spacelike submanifold of codimension two](focal-points-of-a-spacelike-submanifold-of-codimension-two.md).

Suppose that for some $a > 0$, every $\gamma_k$, $k \in N^{+}S$, is defined on $[0, a]$ and has a focal point of $S$ at some parameter in $(0, a]$. Then

$$
\partial J^{+}(S) \subseteq \{\gamma_k(\lambda) : k \in N^{+}S,\ 0 \le \lambda \le a\},
$$

and $\partial J^{+}(S)$ is compact.

## Depends on

- [Closed trapped surface](closed-trapped-surface.md)
- [Global hyperbolicity](../lorentzian-geometry-and-causal-structure/global-hyperbolicity.md)
- [Causal curves and causal futures](../lorentzian-geometry-and-causal-structure/causal-curves-and-causal-futures.md)
- [Geodesics and future null geodesic completeness](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md)
- [Focal points of a spacelike submanifold of codimension two](focal-points-of-a-spacelike-submanifold-of-codimension-two.md)

## Proof depends on

- [Boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md)

## Proof

A point of $\partial J^{+}(S) \setminus S$ lies, by part 3 of that page, on a null geodesic orthogonal to $S$ from some $q \in S$, which after an affine reparametrization is $\gamma_k$ for some $k \in N^{+}S$ over $q$, at some parameter $\lambda$ with no focal point of $S$ in $(0, \lambda)$. Since a focal point occurs at some $\mu \le a$, $\lambda \le \mu \le a$. Points of $S$ are the values at $\lambda = 0$. The right-hand side is the image of the compact set $N^{+}S \times [0, a]$ under the continuous map $(k, \lambda) \mapsto \gamma_k(\lambda)$, so it is compact, and $\partial J^{+}(S)$, a closed subset of it, is compact.

In the [Penrose singularity theorem](penrose-singularity-theorem.md), [focusing](null-congruence-focusing.md) gives the hypothesis with $a = (n-2)/w$ when every orthogonal null geodesic extends to that parameter.

## Sources

- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.6 (if every future-going null geodesic orthogonal to the compact surface $W$ extends beyond its first focal point, reached by affine parameter $(D-2)/w$, then each such geodesic meets $\partial J^{+}(W)$ in a compact initial segment, every point of $\partial J^{+}(W)$ is reached along one of them, and $\partial J^{+}(W)$ is compact), using the structure of $\partial J^{+}(W)$ from Sections 5.2–5.3. https://doi.org/10.1103/RevModPhys.92.045004
- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, proof of Theorem 7.1 (compactness of the achronal boundary $\partial I^{+}(\Sigma)$ of a trapped surface $\Sigma$ under future null completeness, by a limit of orthogonal null geodesics). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
