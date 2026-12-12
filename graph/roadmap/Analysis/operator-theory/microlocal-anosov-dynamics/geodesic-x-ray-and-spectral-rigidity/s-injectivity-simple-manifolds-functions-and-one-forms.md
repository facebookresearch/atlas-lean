# Solenoidal injectivity on simple manifolds for functions and one-forms

On every simple smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$, the geodesic X-ray transform $I_0$ is injective on smooth functions and $I_1$ is solenoidally injective on smooth one-forms, without any curvature sign assumption.

Let $(M, g)$ be a simple smooth Riemannian manifold of dimension $n \ge 2$ with smooth boundary $\partial M$.

**Theorem ($s$-injectivity of $I_0$ and $I_1$ on simple manifolds).**

**Functions ($m = 0$).** If $f \in C^\infty(M)$ satisfies $I_0 f = 0$ on $\partial_+ SM$, then $f \equiv 0$ on $M$.

**One-forms ($m = 1$).** If $\alpha \in C^\infty(M; T^*M)$ satisfies $I_1 \alpha = 0$ on $\partial_+ SM$, then there exists a unique $p \in C^\infty(M)$ with $p|_{\partial M} = 0$ such that $\alpha = d p$.

In both cases, given $I_m f = 0$ on $\partial_+ SM$, the integral function

$$
u(x, v) := \int_0^{\tau(x,v)} (\pi_m^* f)\bigl(\varphi_t(x, v)\bigr)\,dt
$$

is smooth on $SM$ (by regularity of the exit-time transport solution when $I_m f = 0$), solves $X u = -\pi_m^* f$ with $u|_{\partial SM} = 0$, and combines with the Pestov energy identity and the index-form positivity $\|X Z\|_{L^2}^2 - (R Z, Z)_{L^2} \ge 0$ (from absence of conjugate points on a simple manifold) to conclude the proof.

## Depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Has No Conjugate Points](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Proof depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Santaló's integral formula on unit tangent bundles](santalo-formula.md)
- [Has No Conjugate Points](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Theorems 4.4.1 and 6.2.1, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- Yu. E. Anikonov and V. G. Romanov, *On uniqueness of determination of a form of first degree by its integrals along geodesics*, J. Inverse Ill-Posed Probl. 5 (1997), no. 6, 487–490, [DOI: 10.1515/jiip.1997.5.6.487](https://doi.org/10.1515/jiip.1997.5.6.487).
