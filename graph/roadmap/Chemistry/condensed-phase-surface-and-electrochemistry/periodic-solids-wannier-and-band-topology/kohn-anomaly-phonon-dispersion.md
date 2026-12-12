# Kohn Anomaly in Metallic Phonon Dispersion

When a phonon frequency of a metal receives a screening correction proportional to the static Lindhard function, the dispersion stays continuous at twice the Fermi wavevector but its slope diverges logarithmically there, imprinting the Fermi surface on the vibration spectrum.

Let $k_F > 0$ and let $F : (0,\infty) \to \mathbb{R}$ be the static Lindhard function of the three-dimensional electron gas,

$$
F(x) = \frac12 + \frac{1 - x^2}{4x}\ln\left\lvert\frac{1+x}{1-x}\right\rvert \quad (x \ne 1), \qquad F(1) = \frac12 .
$$

Let $q_0 = 2k_F$ and let $I$ be an open interval containing $q_0$. Suppose a phonon branch of an isotropic metal is given on $I$ by

$$
\omega(q)^2 = \Omega(q)^2 - \lambda(q)\,F\!\left(\frac{q}{2k_F}\right),
$$

where $\Omega$ (the frequency without the singular electronic screening contribution) and $\lambda$ (the electron–phonon screening strength) are continuously differentiable on $I$, $\lambda(q_0) \ne 0$, and $\omega(q)^2 > 0$ on $I$, with $\omega(q) > 0$.

Then $F$ is continuous at $1$, $F'(x) = \frac12\ln\lvert 1 - x\rvert + O(1)$ as $x \to 1$ with $x \ne 1$, and consequently $\omega$ is continuous on $I$ and differentiable on $I \setminus \{q_0\}$ with

$$
\omega'(q) = -\frac{\lambda(q_0)}{8k_F\,\omega(q_0)}\ln\lvert q - 2k_F\rvert + O(1) \qquad (q \to 2k_F,\ q \ne 2k_F).
$$

In particular $\lvert\omega'(q)\rvert \to \infty$ as $q \to 2k_F$ from either side, while $\omega(2k_F)$ is finite: the dispersion has a logarithmic kink at $q = 2k_F$.

## Context

Kohn predicted that the abrupt change in the electronic screening at wavevectors spanning the Fermi surface leaves visible kinks in phonon spectra, now routinely measured by inelastic neutron and X-ray scattering to map Fermi surfaces. Strong Kohn anomalies in nested Fermi surfaces are precursors of charge-density-wave and Peierls transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $F = \frac12 + g\,L$ with $g(x) = \frac{1-x^2}{4x}$ and $L(x) = \ln\lvert 1+x\rvert - \ln\lvert 1-x\rvert$. Continuity at $x = 1$ holds since $g(x)\ln\lvert 1-x\rvert \to 0$. Differentiating, $g'(1) = -\frac12$ gives $g'L = \frac12\ln\lvert 1-x\rvert + O(1)$, while $g(x)L'(x) = \frac{g(x)}{1+x} + \frac{g(x)}{1-x}$ stays bounded because $\frac{g(x)}{1-x} = \frac{1+x}{4x}$. Then $2\omega\omega' = (\Omega^2)' - \lambda'F - \frac{\lambda}{2k_F}F'(q/2k_F)$, and the bounded terms together with $\lambda(q) - \lambda(q_0) = O(\lvert q - q_0\rvert)$ and continuity of $\omega$ yield the stated asymptotics. Deriving the model form itself requires the adiabatic electron–phonon dynamical matrix with a static RPA electronic response, which is the physical prerequisite; the analytic part needs only one-variable calculus with logarithmic asymptotics.

## Sources

- [W. Kohn, Image of the Fermi surface in the vibration spectrum of a metal, Phys. Rev. Lett. 2 (1959) 393–394](https://doi.org/10.1103/PhysRevLett.2.393)
