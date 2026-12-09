# Derivative of a map between manifolds

Let $M$ and $M'$ be spaces with atlases modelled, through models with corners $I$ and $I'$, on normed spaces $E$ and $E'$ over a nontrivially normed field $\mathbb{K}$; no smoothness of the transition maps is needed. The derivative of a map $f:M\to M'$ at a point $x$ is a continuous $\mathbb{K}$-linear map $df_x:T_xM\to T_{f(x)}M'$ between tangent spaces, which are copies of $E$ and $E'$. When $f$ is differentiable at $x$ (continuous at $x$ and differentiable when read in charts), $df_x$ is the Fréchet derivative, within the range of $I$, of $f$ written in the extended charts at $x$ and $f(x)$; otherwise $df_x=0$.

## Idea

Near a point, a manifold looks like a piece of a normed space, so a map between manifolds can be differentiated by reading it in charts: $\psi\circ f\circ\varphi^{-1}$ is an ordinary map between subsets of normed spaces, and its Fréchet derivative is a linear map $E\to E'$. Taking the tangent space at every point to be a copy of the model space makes this linear map directly the derivative $T_xM\to T_{f(x)}M'$. The chart at each point is a fixed preferred one, so the definition involves no choices; differentiability does not depend on that choice once the transition maps are $C^1$.

Three conventions matter. First, differentiability includes continuity at the point, since otherwise points near $x$ could leave the chart around $f(x)$. Second, the derivative is taken within the range of the model with corners, so it makes sense at boundary and corner points, as on the half-line $[0,\infty)$; the range of a model with corners has unique differentiability, so the derivative is still determined by $f$ there. Third, a map that is not differentiable at $x$ is given the derivative $0$, so the derivative is always defined.

For example, between two normed spaces with their trivial charts, this derivative is the usual Fréchet derivative. Collecting the derivatives at all points gives the tangent map $TM\to TM'$.

## Statements

- [The derivative of a map at a point](the-derivative-of-a-map-at-a-point.md) — the main definition.
- [Differentiability of a map at a point](differentiability-of-a-map-at-a-point.md) — the condition under which the derivative is the chart derivative.
- [Differentiable maps between manifolds](differentiable-maps-between-manifolds.md) — differentiability at every point.
- [The derivative within a set](the-derivative-within-a-set.md) — the variant that only looks at a subset, as for maps on a closed region.
- [Having a given derivative at a point](having-a-given-derivative-at-a-point.md) — the relational form, saying a given linear map is a derivative.
- [The tangent map of a map](the-tangent-map-of-a-map.md) — all derivatives at once, as a map of tangent bundles.
- [Unique differentiability within a set](unique-differentiability-within-a-set.md) — the condition that makes derivatives within a set unique.
- [The manifold derivative between normed spaces](the-manifold-derivative-between-normed-spaces.md) — agreement with the Fréchet derivative.
- [Charts of the atlas are differentiable](charts-of-the-atlas-are-differentiable.md) — a basic example on a $C^1$ manifold.

## Sources

- Mathlib, [Mathlib/Geometry/Manifold/MFDeriv/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L336 "mfderiv"), for the definitions.
