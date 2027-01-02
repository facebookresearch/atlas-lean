# Commutator of geodesic transport with the fiberwise Szegő projection

Let $SM$ be the unit tangent bundle of a smooth oriented Riemannian surface that is compact and without boundary. Write $X$ for the geodesic vector field. Let $\rho_\theta$ rotate each unit tangent vector by the positive angle $\theta$ in its oriented tangent plane, and let $V$ be its infinitesimal generator: $(Vu)(y)=\left.\frac{d}{d\theta}u(\rho_\theta y)\right|_{\theta=0}$. For a smooth complex-valued function $u$ and an integer $k$, its $k$th fiber mode is

$$
u_k(y)=\frac{1}{2\pi}\int_0^{2\pi} u(\rho_\theta y)\exp(-ik\theta)\,d\theta.
$$

Let $S$ be the fiberwise Szegő projection, which retains exactly the modes with $k\geq 1$. Define $[X,V]=XV-VX$, $\eta_+=(X+i[X,V])/2$, and $\eta_-=(X-i[X,V])/2$. Then

$$
XSu-SXu=\eta_-u_1-\eta_+u_0.
$$

The same identity holds on distributions, with the mode projections and $S$ extended by duality for the Hermitian $L^2$ pairing of Liouville measure, given by angular arc length in the fibers and Riemannian area on the base.

## Depends on

- [Vertical and horizontal gradients on the unit tangent bundle](vertical-and-horizontal-gradients-on-unit-tangent-bundle.md)

## Proof depends on

None.

## Sources

- C. Guillarmou, "Invariant distributions and X-ray transform for Anosov flows", Journal of Differential Geometry 105 (2017), 177–208, doi:10.4310/jdg/1486522813; arXiv:1408.4732v2, Section 3.3, equations (3.6) and (3.9) and Corollary 3.11.
