# Nearest-point fibres in a union of sample balls

Let $M\subseteq\mathbb R^N$ be a nonempty compact smooth submanifold without boundary,
with the induced Riemannian metric. Write $\tau>0$ for its finite reach, the distance
from $M$ to the set of points with more than one nearest point in $M$. Its condition
number is $1/\tau$: $\tau$ is the supremum of the radii $r$ for which the normal map
$(p,v)\mapsto p+v$ embeds the bundle $p\in M$, $v\perp T_pM$, $\|v\|<r$.

For a finite $X\subseteq M$ and $0<\varepsilon<\tau$, let
$U=\bigcup_{x\in X} B_\varepsilon(x)$, using open ambient Euclidean balls.
Each $z\in U$ has a unique nearest point $\pi(z)$ in $M$. The map $\pi:U\to M$
is continuous and for every $p\in M$ its fibre is

$$
\pi^{-1}(p)=U\cap (p+(T_pM)^\perp)\cap B_\tau(p),
$$

where $T_pM$ denotes the linear tangent space.

Suppose further that $\varepsilon<\sqrt{3/5}\,\tau$ and that $X$ is
$\varepsilon/2$-dense: every $p\in M$ has some $x\in X$ with $\|p-x\|<\varepsilon/2$.
For every $p\in M$, the fibre is then star-shaped about $p$: each
$z\in\pi^{-1}(p)$ shares a sample ball with $p$ and $[p,z]\subseteq\pi^{-1}(p)$.

## Depends on

- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Riemannian manifold (distance equal to path length)](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md) for the induced metric, not the distance used for sample balls.
- [Tangent space at a point](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [Orthogonal complement in a Hilbert space](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md) for the point-to-set distance.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md) applied to the negative of the distance from a fixed point.
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- The normal tube and exclusion of open tangent balls of radius $\tau$ (Boissonnat, Lieutier and Wintraecken, Theorem 2 and Corollary 2).
- The two normal-segment estimates of Niyogi, Smale and Weinberger, Lemmas 4.1 and 4.2.

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), §2 and opening of §3 (OF3: condition number, sample and balls);
  §4 (OF7–OF10: projection, Propositions 4.1 and 4.2 and Lemmas 4.1 and 4.2).
- J.-D. Boissonnat, A. Lieutier and M. Wintraecken, [*The reach, metric distortion, geodesic convexity and the variation of tangent spaces*](https://research-explorer.ista.ac.at/download/6671/6741),
  *Journal of Applied and Computational Topology* (2019), §1 (reach), end of §2 (continuity of projection in smaller tubes) and §3.1, Theorem 2 and Corollary 2.
