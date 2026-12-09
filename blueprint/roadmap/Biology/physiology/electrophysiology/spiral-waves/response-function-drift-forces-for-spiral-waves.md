# Response-function drift forces for spiral waves

**Setting.** Consider the reaction–diffusion system
$\partial_t\mathbf u = \mathbf f(\mathbf u) + \mathbf D\nabla^2\mathbf u$ for $\mathbf u(\vec r, t) \in \mathbb{R}^\ell$,
$\ell \ge 2$, $\vec r \in \mathbb{R}^2$, with smooth reaction rates $\mathbf f$ and a matrix $\mathbf D$ of diffusion
coefficients, which this page takes to be constant, real and symmetric (page restriction). A rigidly clockwise-rotating spiral wave has the form
$\mathbf U(\rho(\vec r - \vec R), \vartheta(\vec r - \vec R) + \omega t - \Phi)$, with centre $\vec R = (X, Y)^{\mathsf T}$,
initial phase $\Phi$ and polar coordinates $(\rho, \vartheta)$ about $\vec R$. Here $\omega$ is the angular velocity, taken positive by this page (page
restriction). In the
co-rotating frame, with polar angle $\theta$, the profile $\mathbf U(\rho, \theta)$ and frequency $\omega$ satisfy
$\mathbf f(\mathbf U) - \omega\,\partial_\theta\mathbf U + \mathbf D\nabla^2\mathbf U = \mathbf 0$; the page assumes $\mathbf U$ smooth enough for the
derivatives below.

**Goldstone modes and response functions.** Define the linearized operator
$\mathcal L = \mathbf D\nabla^2 - \omega\,\partial_\theta + \partial_{\mathbf u}\mathbf f(\mathbf U)$
and the Goldstone modes
$\mathbf V^{(0)} = -\partial_\theta\mathbf U$ and
$\mathbf V^{(\pm1)} = -\tfrac12 e^{\mp i\theta}(\partial_\rho \mp i\rho^{-1}\partial_\theta)\mathbf U$. The response
functions $\mathbf W^{(n)}(\rho, \theta)$, $n = 0, \pm1$, whose existence the page assumes, are solutions of
$\mathcal L^+\mathbf W^{(n)} = -in\omega\,\mathbf W^{(n)}$ for the formal adjoint differential operator (not claimed to be a
Hilbert-space adjoint)
$\mathcal L^+ = \mathbf D\nabla^2 + \omega\,\partial_\theta + [\partial_{\mathbf u}\mathbf f(\mathbf U)]^{\mathsf T}$,
normalized by $\langle\mathbf W^{(j)}, \mathbf V^{(k)}\rangle = \delta_{j,k}$, where
$\langle\mathbf w, \mathbf v\rangle = \int_{\mathbb{R}^2}\mathbf w^+(\vec r)\,\mathbf v(\vec r)\,d^2\vec r$. Here $\mathbf w^+=\overline{\mathbf w}^{\mathsf T}$ denotes the conjugate transpose (notation convention). This page assumes that the
integrals $\langle\mathbf W^{(j)}, \mathbf V^{(k)}\rangle$ here and $\langle\mathbf W^{(n)}, \boldsymbol\alpha_n\rangle$ below
converge absolutely over $\mathbb{R}^2$.

**Drift forces.** For a small perturbation $\epsilon\mathbf h(\mathbf u, \vec r, t)$ of the system that is
$2\pi/\omega$-periodic in $t$, let $\tilde{\mathbf h}(\mathbf U, \rho, \theta, \phi)$ be the perturbation in the
co-rotating frame with rotational phase $\phi = \omega t - \Phi$, and put

$$\boldsymbol\alpha_n(\rho, \theta; \vec R, \Phi) = \int_0^{2\pi}e^{-in\phi}\,\tilde{\mathbf h}(\mathbf U, \rho, \theta, \phi)\,\frac{d\phi}{2\pi}, \qquad F_n(\vec R, \Phi) = \big\langle\mathbf W^{(n)}(\rho, \theta), \boldsymbol\alpha_n(\rho, \theta; \vec R, \Phi)\big\rangle, \quad n = 0, 1.$$

Here $\vec F_1 = (\operatorname{Re}F_1, \operatorname{Im}F_1)^{\mathsf T}$.

## Sources

- I. V. Biktasheva, D. Barkley, V. N. Biktashev and A. J. Foulkes, "Computation of the drift velocity of spiral waves
  using response functions", *Physical Review E* 81 (2010), 066202, <https://doi.org/10.1103/PhysRevE.81.066202>;
  published version: Section I (the localization assumption) and Section II.A, Eqs. (1)–(5), on p. 066202-2 and
  Eqs. (6)–(14), including the unnumbered inner-product display before Eq. (9), on p. 066202-3; Section II.B, Eqs. (15)–(17) and the evaluation of $\boldsymbol\alpha_0$, $\boldsymbol\alpha_1$ on
  p. 066202-3.
