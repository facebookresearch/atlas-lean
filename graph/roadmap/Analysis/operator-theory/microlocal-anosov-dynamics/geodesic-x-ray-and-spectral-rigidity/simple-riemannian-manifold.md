# Simple Riemannian manifold

A compact connected Hausdorff second-countable smooth Riemannian manifold $(M, g)$ of dimension $n=m+1 \ge 2$, modelled on the closed half-space, with smooth nonempty boundary $\partial M$, is defined to be simple when $\partial M$ is strictly convex, $(M, g)$ has no conjugate points, and $(M, g)$ is non-trapping.

Let $(M, g)$ be a compact, connected Hausdorff second-countable smooth Riemannian manifold of dimension $n=m+1 \ge 2$, modelled on the closed half-space, with smooth nonempty boundary $\partial M$. Choose a tangent vector field $\nu$ on $M$ that is smooth at every boundary point and restricts to the inward unit normal, let $\nu_{\mathrm{out}}=-\nu$, and use the second fundamental form

$$
\mathrm{II}_x(v, w) := -g_x(\nabla_v \nu, w) = g_x(\nabla_v \nu_{\mathrm{out}}, w) \qquad (v, w \in T_x(\partial M)).
$$

For a boundary chart $\phi_x$, write $\delta_x(v)=D(\phi_x)_x(v)_0$. Boundary tangent vectors satisfy $\delta_x(v)=0$, and the inward unit normal satisfies $|\nu_x|=1$, $\delta_x(\nu_x)>0$, and $g_x(\nu_x,v)=0$ for every such tangent vector.

The manifold $(M, g)$ is defined to be **simple** when:

- **Strict convexity:** $\mathrm{II}_x$ is positive definite on $T_x(\partial M)$ for every $x \in \partial M$;
- **No conjugate points:** no geodesic segment in $M$ contains a pair of conjugate points. More precisely, on every closed geodesic interval $[a,b]$ with $a<b$, every Jacobi field satisfying $J(a)=J(b)=0$ vanishes throughout $[a,b]$. The full-real-time predicate `Manifold.HasNoConjugatePoints` is also required;
- **Non-trapping:** for every $(x, v) \in SM$, there are real numbers $a\le0\le b$ and a maximal unit-speed geodesic $\gamma_{x,v}$ on $[a,b]$, with initial velocity $(x,v)$, boundary endpoints and interior base points on $(a,b)$. The finite exit times are $\tau_-(x,v)=-a$ and $\tau_+(x,v)=b$. Zero exit times are allowed at boundary initial points. Maximality means that no unit-speed geodesic in $M$ on a larger closed interval extends its velocity curve.

Here $SM$ is `Manifold.unitTangentBundle`. A velocity curve $u:\mathbb{R}\to TM$ on a closed interval $S=[a,b]$ is continuous on $S$, has base curve $\gamma(t)=\pi(u(t))$ with velocity $u(t)$, and satisfies $D_tu=0$ on $S$. Its values outside $S$ are unconstrained. Derivatives are taken within $S$, including one-sided derivatives at its endpoints.

For fields $V,V'$ along $\gamma$, the equation $D_tV=V'$ is specified by the velocity link and metric compatibility

$$
\frac{d}{dt}g(V,W\circ\gamma)
=
g(V',W\circ\gamma)+g(V,\nabla_uW)
$$

at every $t\in S$, for every vector field $W$ differentiable at $\gamma(t)$. A Jacobi field $J$ has a field $J'$ with continuous tangent-bundle lifts of both $J$ and $J'$ on $S$, and satisfies $D_tJ=J'$ and $D_tJ'=-R(J,u)u$, using `Manifold.riemannCurvature`.

## Expansion

Statement prerequisites:

- [Unit tangent bundle of a Riemannian manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Has No Conjugate Points](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Definition 3.8.1 and Proposition 3.8.2, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, 1994, Chapter 1, [DOI: 10.1515/9783110900095](https://doi.org/10.1515/9783110900095).
