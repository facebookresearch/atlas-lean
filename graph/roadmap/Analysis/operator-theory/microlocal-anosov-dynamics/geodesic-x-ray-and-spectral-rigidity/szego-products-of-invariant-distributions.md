# Microlocal products of Szegő-projected invariant distributions

Let $(M,g)$ be a closed oriented smooth Riemannian surface with Anosov geodesic flow. Thus the tangent bundle of its unit tangent bundle $SM$ splits continuously and invariantly into the flow direction and bundles on which the flow differential contracts uniformly exponentially in forward and backward time, respectively. Let $X$ generate the geodesic flow, and let $V$ generate the rotation $\rho_\theta$ through positive angle $\theta$ in each oriented unit tangent circle, so that $(Vu)(y)=\left.\frac{d}{d\theta}u(\rho_\theta y)\right|_{\theta=0}$. For a smooth function $u$ and an integer $k$, define its $k$th fiber mode by

$$
u_k(y)=\frac{1}{2\pi}\int_0^{2\pi}u(\rho_\theta y)\exp(-ik\theta)\,d\theta.
$$

The fiberwise Szegő projection $S$ retains exactly the modes with $k\geq 1$. The mode projections and $S$ act on distributions by duality for the Hermitian $L^2$ pairing of Liouville measure, given by angular arc length in the fibers and Riemannian area on the base. Put $\eta_-=(X-i[X,V])/2$ with $[X,V]=XV-VX$. For a covector $\xi$ at $y\in SM$, let $p_V(y,\xi)=\xi(V_y)$. Let $a$ and $b$ be complex distributions on $SM$ with all even fiber modes zero. Suppose there is a classical order-zero pseudodifferential operator $B$ on $SM$ such that $Ba$ and $Bb$ belong to $H^2(SM)$ and the microsupport of $\mathrm{Id}-B$ is disjoint from a conic neighborhood of the nonzero covectors where $p_V=0$. Here $H^2$ is the $L^2$ Sobolev space of order two, and microsupport records the nonzero cotangent directions in which the operator symbol is not rapidly decreasing. Assume also that $Xa=Xb=0$ and $\eta_-a_1=\eta_-b_1=0$. Then the distributional product $w=(Sa)(Sb)$ is well defined, with $Xw=0$ and $Sw=w$. It can be written as the sum of an $H^2(SM)$ distribution and a distribution whose wavefront set is contained in the region $p_V>0$. The wavefront set records the nonzero cotangent directions in which the localized Fourier transform of a distribution fails to decay rapidly.

## Depends on

- [Vertical and horizontal gradients on the unit tangent bundle](vertical-and-horizontal-gradients-on-unit-tangent-bundle.md)

## Proof depends on

- [Commutator of geodesic transport with the fiberwise Szegő projection](fiber-szego-transport-commutator.md)

## Sources

- C. Guillarmou, "Invariant distributions and X-ray transform for Anosov flows", Journal of Differential Geometry 105 (2017), 177–208, doi:10.4310/jdg/1486522813; arXiv:1408.4732v2, Section 3.3, Corollary 3.11.
