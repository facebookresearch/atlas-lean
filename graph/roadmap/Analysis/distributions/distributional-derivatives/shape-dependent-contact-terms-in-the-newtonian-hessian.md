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

- [Free-space fundamental solution of the negative Laplacian](../../potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): $\Phi$ is the three-dimensional fundamental solution for the negative Laplacian. The point mass $\delta_0$ acts by $\delta_0(\varphi)=\varphi(0)$.
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md): $\partial_i\partial_j$ means two coordinate derivatives. Off the origin it is ordinary differentiation; across the origin it means differentiating the locally integrable kernel as a distribution.

## Proof depends on

- [The full derivative of a distribution](exists-fderiv-distribution.md): differentiation moves a coordinate derivative to the test with a minus sign. The first derivative of $\Phi$ is the locally integrable function $-\omega_i/(4\pi r^2)$: in deriving it by deleting a ball, the boundary term from $\Phi$ is $O(\varepsilon)$. The spherical limit $T^1$ exists because the sphere average of $A_{ij}$ is zero by sign and permutation symmetry, while $\varphi(r\omega)-\varphi(0)=O(r)$ makes the radial integral with weight $dr/r$ convergent.
- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): on a spherical annulus integrate the derivative of $\varphi\,\partial_i\Phi$ in coordinate $j$ (equivalently use the first identity with the linear coordinate $x_j$). Take the outer radius beyond the test support. On the inner sphere the outward normal to the annulus is $-\omega$, hence $-\int\partial_i\Phi\,\partial_j\varphi$ equals the integral of the classical Hessian minus the boundary average of $\omega_i\omega_j\varphi(\varepsilon\omega)$. This tends to $T^1_{ij}(\varphi)-(\delta_{ij}/3)\varphi(0)$. For a general cutoff subtract the spherical integral before taking the limit: the difference is minus the angular average of $A_{ij}\int_\varepsilon^{\varepsilon\rho}\varphi(r\omega)\,dr/r$. It tends to minus the average of $A_{ij}\log\rho$ times $\varphi(0)$, since $\rho$ is bounded above and below away from zero. Moving this term to the opposite side gives the stated sign.
- [First fundamental form of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md): to realize a prescribed real symmetric traceless correction $M$, take $\log\rho(\omega)=(5/2)\omega^\mathsf{T}M\omega$. This is bounded on the unit sphere, so its exponential is admissible. For uniform $\omega$, the coordinate along any given unit axis is uniform on $[-1,1]$ (the spherical area strip has element $2\pi\,dt$). Thus $\mathbb E[(v\cdot\omega)^4]=|v|^4/5$ for real $v$. Comparing polynomial coefficients gives $\mathbb E[\omega_i\omega_j\omega_k\omega_l]=(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/15$. Contracting with $M$ yields $\mathbb E[A_{ij}\log\rho]=M_{ij}$. Conversely $A$ is symmetric and traceless pointwise, so its logarithm-weighted average can change no trace. Taking the trace therefore recovers $-\Delta\Phi=\delta_0$. Since $\Phi$ has polynomial growth at infinity and is locally integrable, this also supplies a tempered fundamental solution (use $-\Phi$ for $+\Delta$).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=352), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.3, (11.3.4)–(11.3.5) and Remark 11.3.2(a), printed pp. 342–343; compare the sphere excision in §7.2.2, (7.2.5)–(7.2.6), p. 252. Ivrii computes the distributional Laplacian with the opposite fundamental-solution sign. The componentwise second derivatives, the shaped cutoffs, and the realization of every trace-preserving correction are deductions.
