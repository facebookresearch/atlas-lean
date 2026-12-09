# Simple Riemannian manifold

A compact connected smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$ with smooth nonempty boundary $\partial M$ is defined to be simple when $\partial M$ is strictly convex, $(M, g)$ has no conjugate points, and $(M, g)$ is non-trapping.

Let $(M, g)$ be a compact, connected smooth Riemannian manifold of dimension $n \ge 2$ with smooth nonempty boundary $\partial M$, inward unit normal $\nu$, outward unit normal $\nu_{\mathrm{out}} = -\nu$, and second fundamental form

$$
\mathrm{II}_x(v, w) := -g_x(\nabla_v \nu, w) = g_x(\nabla_v \nu_{\mathrm{out}}, w) \qquad (v, w \in T_x(\partial M)),
$$

under which the Euclidean unit ball $\overline{B}^n \subset \mathbb{R}^n$ has $\mathrm{II}_x(v, v) = |v|^2 > 0$. The manifold $(M, g)$ is defined to be **simple** when:

- **Strict convexity:** $\mathrm{II}_x$ is positive definite on $T_x(\partial M)$ for every $x \in \partial M$;
- **No conjugate points:** no geodesic segment in $M$ contains a pair of conjugate points;
- **Non-trapping:** for every $(x, v) \in SM$, the maximal unit-speed geodesic $\gamma_{x,v}$ reaches $\partial M$ in finite forward and backward time $\tau_\pm(x, v) < \infty$.

## Remarks

- By Proposition 3.8.2 of Paternain–Salo–Uhlmann (2023), a compact connected smooth manifold with strictly convex smooth boundary is simple if and only if for every $x \in M$, the exponential map $\exp_x : \exp_x^{-1}(M) \to M$ is a diffeomorphism (so $M$ is diffeomorphic to the closed $n$-ball and any two points are joined by a unique geodesic in $M$).

## Depends on

- [Unit tangent bundle of a Riemannian manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Has No Conjugate Points](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Proof depends on

None.

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Definition 3.8.1 and Proposition 3.8.2, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, 1994, Chapter 1, [DOI: 10.1515/9783110900095](https://doi.org/10.1515/9783110900095).
