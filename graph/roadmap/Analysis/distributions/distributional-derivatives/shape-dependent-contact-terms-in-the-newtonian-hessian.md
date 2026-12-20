# How the cutoff shape changes the point mass in the Newtonian Hessian

In $\mathbb R^3$ use $\Phi(x)=1/(4\pi|x|)$, so $-\Delta\Phi=\delta_0$. Write $x=r\omega$ and $A_{ij}(\omega)=3\omega_i\omega_j-\delta_{ij}$ for $1\le i,j\le3$. Fix a smooth strictly positive function $\rho$ on the unit sphere. For smooth compactly supported tests $\varphi$, define the radially truncated second derivative by

$$
 T_{ij}^{\rho}(\varphi)=\lim_{\varepsilon\downarrow0}\int_{r>\varepsilon\rho(\omega)}\frac{A_{ij}(\omega)}{4\pi r^3}\varphi(x)\,dx.
$$

This limit exists, and the distributional Hessian satisfies

$$
 \partial_i\partial_j\Phi=T_{ij}^{\rho}+C_{ij}(\rho)\delta_0,\qquad C_{ij}(\rho)=-\frac{\delta_{ij}}3+\frac1{4\pi}\int_{S^2} A_{ij}(\omega)\log\rho(\omega)\,dS(\omega).
$$

As $\rho$ varies the coefficient matrices are **exactly** the real symmetric matrices with trace $-1$. In particular the spherical cutoff gives $-I/3$, but this need not hold componentwise for other cutoffs. The Hessian itself does not depend on the cutoff.

## Depends on

- [Free-space fundamental solution of the negative Laplacian](../../potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): $\Phi$ is the three-dimensional fundamental solution for the negative Laplacian.
- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md): the point mass $\delta_0$ acts by $\delta_0(\varphi)=\varphi(0)$.
- [The full derivative of a distribution](exists-fderiv-distribution.md): across the origin, $\partial_i\partial_j\Phi$ is the distributional derivative of the locally integrable kernel, $(\partial_i\partial_j\Phi)(\varphi)=\int\Phi\,\partial_i\partial_j\varphi\,dx$.
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md): $\partial_i\partial_j$ means two coordinate derivatives. Off the origin it is ordinary differentiation.
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md): $\omega=x/|x|$ ranges over $S^2$, where $\rho$ is defined.
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): $dS$ is surface measure on $S^2$, the boundary of the unit ball.
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): $\log\rho$ is defined because $\rho>0$.

## Proof depends on

- [Gradient of the free-space fundamental solution](../../potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md)
- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)

## Expansion

A good expansion links:

- a page on integration in polar coordinates on $\mathbb R^3$, $dx=r^2\,dr\,dS(\omega)$;
- a page on the second and fourth moments of surface measure on $S^2$, $\int_{S^2}\omega_i\omega_j\,dS=\frac{4\pi}3\delta_{ij}$ and $\int_{S^2}\omega_i\omega_j\omega_k\omega_l\,dS=\frac{4\pi}{15}(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=352), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.3, (11.3.4)–(11.3.5) and Remark 11.3.2(a), printed pp. 342–343, for the three-dimensional fundamental solution of the Laplacian; Ivrii's has the opposite sign, so $\Phi$ is minus his. The main result is derived here.
