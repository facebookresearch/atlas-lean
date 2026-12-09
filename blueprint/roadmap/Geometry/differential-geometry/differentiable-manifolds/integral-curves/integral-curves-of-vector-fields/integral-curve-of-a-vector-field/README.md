# Integral curve of a vector field

Let $M$ be a topological space with an atlas of charts, modelled by a model with corners $I$ on a real normed space $E$, and let $v$ be a vector field on $M$, that is, any choice of tangent vector $v(x)\in T_xM$ at each point. A curve $\gamma:\mathbb{R}\to M$ is a (global) integral curve of $v$ when, at every time $t\in\mathbb{R}$, $\gamma$ is differentiable with velocity $\gamma'(t)=v(\gamma(t))$. Two variants ask this only for the times in a set $s\subseteq\mathbb{R}$, with derivatives taken relative to $s$, or only for the times in some neighbourhood of a given time $t_0$. The definitions need no manifold, Hausdorff or completeness assumption and no regularity of $v$.

## Idea

An integral curve is a path that follows the arrows of the vector field: at each moment its velocity is the arrow at its current position. In a chart this is the ordinary differential equation $\gamma'=v(\gamma)$, so integral curves are the manifold version of solutions of autonomous ODEs, and they are the trajectories of the flow of $v$.

On $\mathbb{R}^2$ the rotation field $v(x,y)=(-y,x)$ has the integral curves $t\mapsto(r\cos(t+c),r\sin(t+c))$: circles, which are periodic, together with the constant curve at the origin. On $\mathbb{R}$ the field $v(x)=1+x^2$ has the integral curve $\gamma(t)=\tan t$ through $0$, which escapes to infinity at $t=\pm\pi/2$, so only a local integral curve exists there. This is why existence is first proved locally, and why a uniform lower bound on the existence time is what turns local curves into global ones. Uniqueness uses the Hausdorff property: on the line with two origins, a curve can switch branches at the doubled point.

The statements below give the three definitions, local existence for a $C^1$ field at an interior point, uniqueness of global integral curves, global existence from a uniform existence time, the dichotomy that a global integral curve is either periodic or injective, and the maximality of the maximal integral curve through a point.

## Statements

- [Global integral curve](global-integral-curve.md) — the main definition: the velocity equation at every time.
- [Integral curve on a set of times](integral-curve-on-a-set-of-times.md) — the velocity equation only for times in a given set.
- [Local integral curve near a time](local-integral-curve-near-a-time.md) — the velocity equation on some neighbourhood of a given time.
- [Local existence of integral curves](local-existence-of-integral-curves.md) — on a manifold modelled on a Banach space, a field that is $C^1$ at an interior point has a local integral curve through it.
- [Uniqueness of global integral curves](uniqueness-of-global-integral-curves.md) — on a Hausdorff manifold, two global integral curves of a $C^1$ field that meet at one time are equal, provided the first stays in the interior.
- [Global integral curves from a uniform existence time](global-integral-curves-from-a-uniform-time.md) — the uniform time lemma: local curves on a fixed interval give global ones.
- [A global integral curve is periodic or injective](integral-curve-periodic-or-injective.md) — the dichotomy for global integral curves.
- [Maximality of the domain](subset-maximal-mintegral-curve-domain.md) — the times of an integral curve through $p$ on an open interval around $0$ lie in the maximal domain.
- [Maximality of the curve](eq-on-maximal-mintegral-curve.md) — for a $C^1$ field on a Hausdorff manifold without boundary, such a curve agrees with the maximal integral curve.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean#L76 "IsMIntegralCurve").
- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean#L66 "exists_isMIntegralCurveAt_of_contMDiffAt").
- Mathlib, [`Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean#L168 "exists_isMIntegralCurve_of_isMIntegralCurveOn").
