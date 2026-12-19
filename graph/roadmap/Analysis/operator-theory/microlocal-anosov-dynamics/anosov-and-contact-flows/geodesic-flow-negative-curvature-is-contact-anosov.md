# Geodesic flows on negatively curved manifolds are contact Anosov

On any closed smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$ with strictly negative sectional curvature everywhere, the unit geodesic flow on $SM$ is a contact Anosov flow with respect to the canonical contact form $\alpha$.

Let $(M, g)$ be a closed smooth Riemannian manifold of dimension $n \ge 2$ whose sectional curvature satisfies $K(\sigma) \le -\kappa^2 < 0$ for every two-plane $\sigma \subset T_x M$ and every $x \in M$, where $\kappa > 0$. Let $\varphi_t : SM \to SM$ be the geodesic flow on the unit tangent bundle equipped with the Sasaki metric $G$ and canonical contact form $\alpha$.

**Theorem (Anosov).** The unit geodesic flow $\varphi_t$ on $SM$ is a contact Anosov flow. Specifically, the contact distribution $\ker \alpha$ splits continuously and $d\varphi_t$-invariantly as $\ker \alpha = E_s \oplus E_u$ with $\dim E_s = \dim E_u = n - 1$, where vectors $\xi \in E_s(v)$ (respectively $E_u(v)$) correspond to orthogonal Jacobi fields $J(t)$ along $\gamma_v$ remaining bounded as $t \to +\infty$ (respectively $t \to -\infty$), and there exists $C \ge 1$ such that for all $v \in SM$ and $t \ge 0$,

$$
|d\varphi_t(v) \xi|_G \le C e^{-\kappa t} |\xi|_G \quad (\xi \in E_s(v)), \qquad |d\varphi_{-t}(v) \xi|_G \le C e^{-\kappa t} |\xi|_G \quad (\xi \in E_u(v)).
$$

In particular, $(M, g)$ has no conjugate points.

## Depends on

- [Contact Anosov flow](contact-anosov-flow.md)
- [Canonical contact structure on the unit tangent bundle](canonical-contact-structure-on-unit-tangent-bundle.md)
- [Sectional curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Jacobi fields along a geodesic](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)

## Proof depends on

- [Contact Anosov flow](contact-anosov-flow.md)
- [Contact and Reeb properties of the canonical Liouville form on $SM$](geodesic-vector-field-is-reeb-field.md)
- [Sectional curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Jacobi fields along a geodesic](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Jacobi equation along a curve](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/satisfies-jacobi-equation.md)
- [Has No Conjugate Points](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 17.6.2, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- W. Klingenberg, *Riemannian manifolds with geodesic flow of Anosov type*, Ann. of Math. (2) 99 (1974), 1–13, [DOI: 10.2307/1971011](https://doi.org/10.2307/1971011).
- P. Eberlein, *When is a geodesic flow of Anosov type? I*, J. Differential Geom. 8 (1973), 437–463, [DOI: 10.4310/jdg/1214431801](https://doi.org/10.4310/jdg/1214431801).
- G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999, §3.1, [DOI: 10.1007/978-1-4612-1600-1](https://doi.org/10.1007/978-1-4612-1600-1).
