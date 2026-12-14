# Ott–Antonsen invariant manifold for globally coupled phase oscillators

For the continuum limit of the Kuramoto model of globally coupled phase oscillators, and the extensions treated by Ott and Antonsen (2008), describe the state by a density $f(\omega, \theta, t)$ of oscillators with natural frequency $\omega$, distributed with density $g$, and phase $\theta$. The source considers densities of the form

$$f = \frac{g(\omega)}{2\pi}\Bigl[1 + \sum_{n \ge 1}\bigl(\alpha(\omega, t)^n e^{in\theta} + \text{c.c.}\bigr)\Bigr],$$

(the series is unnumbered in the source), for which the evolution equation reduces to the single equation $\partial_t\alpha + (K/2)(r\alpha^2 - r^*) + i\omega\alpha = 0$ (Eq. (6)), independent of the Fourier mode, where $r$ is the order parameter. The series converges, to the Poisson kernel $\frac{g(\omega)}{2\pi}\,\frac{1 - |\alpha|^2}{|1 - \alpha e^{i\theta}|^2}$ (the summed form, Eq. (8)), exactly when $|\alpha| < 1$; the case $|\alpha| = 1$ gives no density, only a Dirac measure in $\theta$ as a weak limit. The source shows that Eq. (6) leaves the circle $|\alpha| = 1$ invariant for real $\omega$ (Eq. (9)), so $|\alpha| < 1$ is preserved. Let $M$ be the set of such densities with $|\alpha(\omega, t)| < 1$ for real $\omega$ and $\alpha$ analytically continuable into the lower half $\omega$-plane, without singularities there and with $|\alpha| \to 0$ as $\operatorname{Im}\omega \to -\infty$; these conditions are preserved by Eq. (6), so $M$ is invariant under the dynamics. For a Lorentzian $g$ the order parameter on $M$ obeys a closed low-dimensional ordinary differential equation (Eq. (10) for $\rho = |r|$, with constant phase, for the Lorentzian centered at $0$ with half-width $1$; Eq. (14) is the corresponding equation for the extension with external forcing), which gives an exact solution for the macroscopic nonlinear dynamics of the Kuramoto model.

## Depends on

- [Velocity](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/velocity.md)
- [Admissible](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/admissible.md)
- [Poisson Density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md)
- [Rational form of the Ott–Antonsen density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density-eq-div-norm-sq.md)
- [Ansatz Field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field.md)
- [Damping and rotation in the ansatz field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field-eq-damping-add.md)
- [The ansatz solves the continuity equation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/continuity-poisson-density.md)
- [For continuous r and Im w ≤ 0, the open unit disk is forward invariant](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/exists-unique-ansatz-solution.md)
- [Density and order-parameter moment](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density-moments.md)
- [Lorentzian evaluation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/integral-mul-lorentzian.md)
- [Order Field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/order-field.md)
- [The Lorentzian ansatz manifold is invariant and closes on the order parameter](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/exists-order-parameter-invariant.md)
- [Radial form of the undriven order field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/order-field-undriven-eq-smul.md)
- [The Kuramoto reduction](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/has-deriv-at-norm-order.md)

## Proof depends on

- [Rational form of the Ott–Antonsen density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density-eq-div-norm-sq.md)
- [Damping and rotation in the ansatz field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field-eq-damping-add.md)
- [The ansatz solves the continuity equation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/continuity-poisson-density.md)
- [For continuous r and Im w ≤ 0, the open unit disk is forward invariant](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/exists-unique-ansatz-solution.md)
- [Density and order-parameter moment](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density-moments.md)
- [Lorentzian evaluation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/integral-mul-lorentzian.md)
- [The Lorentzian ansatz manifold is invariant and closes on the order parameter](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/exists-order-parameter-invariant.md)
- [Radial form of the undriven order field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/order-field-undriven-eq-smul.md)
- [The Kuramoto reduction](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/has-deriv-at-norm-order.md)

## Expansion

1. Substitution of the Fourier-series ansatz: the same evolution equation for its complex parameter in every Fourier mode, convergence of the series for ansatz parameters of modulus strictly less than one, and its summation to the Poisson-kernel density (Section III, the unnumbered Fourier expansion and Eqs. (6)–(8)). The linked continuity-equation result states the property of the Poisson density directly.
2. Invariance of the unit circle for real natural frequencies, and the Dirac-measure boundary interpretation of the density (Section III, Eqs. (8)–(9)). The linked forward-invariance result treats the open unit disk.
3. Preservation of the source's lower-half-plane analyticity and decay conditions in their full scope, including the boundary of its invariant manifold (Section III). The linked Lorentzian invariance result treats the strict-real-boundary subclass Admissible; its closure uses half-width one, while the separate Lorentzian evaluation permits any positive half-width.
4. The incoherent and partially locked fixed points and the Kuramoto critical coupling (Section III, Eq. (10)). The linked Kuramoto reduction states radial evolution and constant phase at a nonzero order parameter.
5. For each extension in Section IV, the model's continuity equation, order parameter, coupling term, and reduction steps beyond those stated by the linked pages, including the externally forced model of Eq. (14).
6. A source-located account of the numerical comparison between attractors on the invariant manifold and those of the full dynamics, distinguished from a theorem that every initial density converges to the manifold.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, Sections III–IV, Eqs. (4)–(10), (13)–(14). <https://arxiv.org/abs/0806.0004>
