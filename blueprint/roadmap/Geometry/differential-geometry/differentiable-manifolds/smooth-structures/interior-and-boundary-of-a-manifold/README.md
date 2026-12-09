# Interior and boundary of a manifold

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed $\mathbb{k}$-vector space $E$ with model space $H$, and $M$ a topological space charted on $H$. A point $x\in M$ is an interior point when the extended chart at $x$ sends $x$ into the interior of the range $I(H)$ in $E$, and a boundary point when it sends $x$ to the frontier of $I(H)$; the interior and the boundary of $M$ are the sets of such points. Every point is in one of the two sets, and for a $C^n$ manifold with $n\ne 0$ the interior is open. A manifold without boundary is one all of whose points are interior points.

## Idea

For a manifold modelled on the closed half-space $\{x_d\ge 0\}$, a point is a boundary point when its chart image has last coordinate $x_d=0$. The closed unit disc, as a manifold with boundary, has the unit circle as its boundary, while $\mathbb{R}^d$ modelled on itself has empty boundary. This boundary comes from the charts of $M$ read through $I$, not from an embedding of $M$ in a larger space, so it differs from the topological boundary of a subset of an ambient space.

Being boundaryless can come from the model or from the manifold. If the model's range is all of $E$, every point is interior. But the open half-space $\{x_d>0\}$, charted by its inclusion into the closed half-space, also has only interior points although its model has boundary. For $C^1$ manifolds the interior is open and the boundary closed.

## Statements

- [Interior of a manifold](interior-of-a-manifold.md) — the definition of the interior.
- [Boundary of a manifold](boundary-of-a-manifold.md) — the definition of the boundary.
- [Every point is interior or boundary](every-point-is-interior-or-boundary.md) — the two sets cover the manifold.
- [The interior of a C^1 manifold is open](interior-of-a-c1-manifold-is-open.md) — a basic topological property of the interior.
- [Manifold without boundary](manifold-without-boundary.md) — the manifolds with empty boundary.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L102 "ModelWithCorners.interior"), where the declarations of this card are stated.
