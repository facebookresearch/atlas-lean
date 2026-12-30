# Boundary return map of a convex planar billiard

Let $B$ be a nonempty bounded convex open subset of $\mathbb R^2$ with piecewise $C^\infty$ boundary of length $L$. Orient the boundary with $B$ to the left and write $q(s)$ for its arclength parametrization, with $s$ taken modulo $L$.

At a regular boundary point $q$ let $\tau(q)$ be the oriented unit tangent and $\nu(q)$ the inward unit normal. The collision section records $q$ and the outgoing unit velocity

$$
v=\cos\theta\,\tau(q)+\sin\theta\,\nu(q),\qquad 0<\theta<\pi.
$$

For a smooth strictly convex table this is the open cylinder $(\mathbb R/L\mathbb Z)\times(0,\pi)$ in the coordinates $(s,\theta)$. The angle is measured from the tangent, not from the normal.

The **collision map** $T$ is the first return to this section under unit-speed motion with elastic reflection. For $q'=q+tv$ the next boundary hit ($t>0$ and $q+uv\in B$ for $0<u<t$), set

$$
T(q,v)=\bigl(q',v-2\langle v,\nu(q')\rangle\nu(q')\bigr).
$$

This rule is used only for regular endpoints. It gives no reflection at a corner. The returned velocity is the one immediately after the impact.

## Depends on

- [Is Billiard Table](../undecidable-billiard-trajectory-problems/is-billiard-table.md), for the planar table.
- [Convex set](../../../Geometry/convex-geometry/convex-set.md), for convexity of $B$.
- [Positive mixtures of distinct points](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/strict-convexity-of-a-set/positive-mixtures-of-distinct-points.md), applied to the closed table in the strictly convex case.
- [Is Inward Unit Normal](../undecidable-billiard-trajectory-problems/is-inward-unit-normal.md), for $\nu$ on the smooth arcs.
- [Regular Path](../undecidable-billiard-trajectory-problems/regular-path.md), for the straight motion and reflection rule.

## Proof depends on

This is a definition on regular flights.

## Related results

- [Billiard Flow](../undecidable-billiard-trajectory-problems/billiard-flow.md), for evolution between interior states rather than the boundary section.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=12), PDF of 20 February 2010, §2.5, pp. 12–13, for the outgoing velocity, first return and tangent angle. Here the boundary coordinate has period $L$ instead of $2\pi$.
