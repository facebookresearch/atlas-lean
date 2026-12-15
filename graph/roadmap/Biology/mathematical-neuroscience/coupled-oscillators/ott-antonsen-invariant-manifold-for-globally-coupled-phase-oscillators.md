# Ott–Antonsen invariant manifold for globally coupled phase oscillators

For the continuum limit of the Kuramoto model of globally coupled phase oscillators, and the extensions treated by Ott and Antonsen (2008), describe the state by a density $f(\omega, \theta, t)$ of oscillators with natural frequency $\omega$, distributed with density $g$, and phase $\theta$. The source considers densities of the form

$$f = \frac{g(\omega)}{2\pi}\Bigl[1 + \sum_{n \ge 1}\bigl(\alpha(\omega, t)^n e^{in\theta} + \text{c.c.}\bigr)\Bigr],$$

(the series is unnumbered in the source), for which the evolution equation reduces to the single equation $\partial_t\alpha + (K/2)(r\alpha^2 - r^*) + i\omega\alpha = 0$ (Eq. (6)), independent of the Fourier mode, where $r$ is the order parameter. The series converges, to the Poisson kernel $\frac{g(\omega)}{2\pi}\,\frac{1 - |\alpha|^2}{|1 - \alpha e^{i\theta}|^2}$ (the summed form, Eq. (8)), exactly when $|\alpha| < 1$; the case $|\alpha| = 1$ gives no density, only a Dirac measure in $\theta$ as a weak limit. The source shows that Eq. (6) leaves the circle $|\alpha| = 1$ invariant for real $\omega$ (Eq. (9)), so $|\alpha| < 1$ is preserved. Let $M$ be the set of such densities with $|\alpha(\omega, t)| < 1$ for real $\omega$ and $\alpha$ analytically continuable into the lower half $\omega$-plane, without singularities there and with $|\alpha| \to 0$ as $\operatorname{Im}\omega \to -\infty$; these conditions are preserved by Eq. (6), so $M$ is invariant under the dynamics. For a Lorentzian $g$ the order parameter on $M$ obeys a closed low-dimensional ordinary differential equation (Eq. (10) for $\rho = |r|$, with constant phase, for the Lorentzian centered at $0$ with half-width $1$; Eq. (14) is the corresponding equation for the extension with external forcing), which gives an exact solution for the macroscopic nonlinear dynamics of the Kuramoto model.

## Depends on

- [Velocity](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/velocity.md)
- [Admissible](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/admissible.md)
- [Poisson Density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md)
- [Ansatz Field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field.md)
- [Order Field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/order-field.md)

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

1. Prove that the analyticity and decay conditions defining the invariant manifold are preserved by Eq. (6) (Section III).
2. Prove that for the externally driven model, Eq. (13), with a Lorentzian frequency distribution of unit width centered at $\omega_0$, the order parameter on the invariant manifold satisfies Eq. (14), $\dot r+\tfrac12\{(Kr+\Lambda)^*r^2-(Kr+\Lambda)\}+[1+i(\Omega-\omega_0)]r=0$ (Section IV.b).

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, Eqs. (6), (8), (9), (10), (14). <https://arxiv.org/abs/0806.0004>
