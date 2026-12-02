# Focal points of a spacelike submanifold of codimension two

**Definition.** A focal point of a spacelike submanifold $S$ of codimension two along a null geodesic orthogonal to $S$ is a point where a nearby null geodesic orthogonal to $S$ meets it to first order.

Let $(M, g, T)$ be a [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n \ge 3$ and $S \subseteq M$ an embedded smooth spacelike submanifold of dimension $n - 2$, and let $\gamma \colon [0, b) \to M$ be a [null geodesic](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md) with $\gamma(0) = q \in S$ and $\gamma'(0) \perp T_q S$. A variation of $\gamma$ through null geodesics orthogonal to $S$ is a smooth map $\Gamma(s, \lambda)$, $|s| < \varepsilon$, with $\Gamma(0, \cdot) = \gamma$, such that each $\lambda \mapsto \Gamma(s, \lambda)$ is a null geodesic with $\Gamma(s, 0) \in S$ and $\partial_\lambda \Gamma(s, 0) \perp T_{\Gamma(s, 0)} S$. Its variation field $J(\lambda) = \partial_s \Gamma(0, \lambda)$ is a Jacobi field along $\gamma$. A point $\gamma(\lambda_0)$ with $\lambda_0 > 0$ is a focal point of $S$ along $\gamma$ if some such variation has a variation field $J$ that is not identically zero and has $J(\lambda_0) = 0$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Geodesics and future null geodesic completeness](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md)

## Proof depends on

None.

## Remarks

Equivalently, with the normalized future null normal bundle $N^{+}S$ of [closed trapped surface](closed-trapped-surface.md), $\gamma(\lambda_0)$ is a focal point along $\gamma(\lambda) = \exp_q(\lambda k)$, $k \in N^{+}S$, exactly when the map $(k', \lambda) \mapsto \exp(\lambda k')$ on $N^{+}S \times \mathbb{R}$ fails to be an immersion at $(k, \lambda_0)$. Before the first focal point, these null geodesics sweep out a [smooth null hypersurface](smooth-null-hypersurface-before-the-first-focal-point.md); beyond it, a null geodesic orthogonal to $S$ enters the timelike future of $S$ ([boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md)).

## Sources

- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.2 and Figure 28 (a point $q'$ on an orthogonal null geodesic from $W$ is a focal point if the segment from $W$ to $q'$ can be displaced slightly to a nearby null geodesic, also connecting $W$ to $q'$ and orthogonal to $W$). https://doi.org/10.1103/RevModPhys.92.045004
- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, proof of Theorem 7.1 (a null focal point to $\Sigma$ along $\eta$ is a point where nearby null normal geodesics cross $\eta$ to first order; without one, the exponential map restricted to the null normal bundle is nonsingular along $\eta$). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
