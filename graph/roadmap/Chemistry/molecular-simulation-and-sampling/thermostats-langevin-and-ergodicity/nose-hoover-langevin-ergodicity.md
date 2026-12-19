# Ergodicity of the Nose-Hoover-Langevin Thermostat

Adding Ornstein-Uhlenbeck noise to the Nose-Hoover thermostat variable alone preserves the extended canonical measure and, under Hormander's bracket condition and controllability, makes it the unique invariant measure, restoring ergodicity for systems such as the harmonic oscillator.

Let $n \ge 1$, let $M$ be a constant symmetric positive-definite $n\times n$ matrix, $V \in C^\infty(\mathbb{R}^n)$ with $\int e^{-\beta V} dq < \infty$, $k_B T > 0$, $\beta = 1/(k_B T)$, thermostat mass $\mu_\xi > 0$ and thermostat friction $\gamma > 0$. With $H(q,p) = \frac{1}{2}p\cdot M^{-1}p + V(q)$, the Nose-Hoover-Langevin dynamics on $\mathbb{R}^n\times\mathbb{R}^n\times\mathbb{R}$ is

$$
dq = M^{-1}p\, dt, \qquad dp = \left(-\nabla V(q) - \xi p\right) dt, \qquad d\xi = \left(\frac{p\cdot M^{-1}p - n k_B T}{\mu_\xi} - \gamma\xi\right) dt + \sqrt{\frac{2\gamma k_B T}{\mu_\xi}}\, dW,
$$

with $W$ a scalar Brownian motion. Assume solutions exist for all times. Let $\pi$ be the probability measure proportional to $\exp\left(-\beta\left(H(q,p) + \frac{\mu_\xi \xi^2}{2}\right)\right)$.

Then $\pi$ is invariant. Suppose further that (a) the drift and noise vector fields satisfy the parabolic Hormander condition at every point of $\mathbb{R}^{2n+1}$, and (b) the associated deterministic control system, with the noise replaced by a control $u \in L^2_{\mathrm{loc}}$, is approximately controllable (every open set is reachable from every point). Then $\pi$ is the unique invariant probability measure, and for every $\varphi \in L^1(\pi)$ and $\pi$-almost every initial condition, $\frac{1}{T}\int_0^T \varphi(q_t,p_t,\xi_t)\,dt \to \int\varphi\, d\pi$ almost surely as $T\to\infty$. Conditions (a) and (b) hold for the one-dimensional harmonic oscillator $n = 1$, $V(q) = \frac{1}{2}\omega^2 q^2$ with $\omega > 0$, for which the deterministic Nose-Hoover dynamics is not ergodic at large thermostat mass.

## Context

Nose-Hoover-Langevin is a gentle stochastic thermostat: noise enters through a single scalar variable, so the physical dynamics is perturbed only weakly, yet ergodicity is restored. It is a standard remedy for the non-ergodicity of deterministic thermostats.

## Depends on

- [Canonical Invariant Measure of Nose-Hoover Dynamics](nose-hoover-invariant-measure.md)

## Proof depends on

- [Canonical Invariant Measure of Nose-Hoover Dynamics](nose-hoover-invariant-measure.md)
- [Non-Ergodicity of the Nose-Hoover Thermostatted Harmonic Oscillator](nose-hoover-harmonic-non-ergodic.md)

## Expansion

Invariance follows because the Nose-Hoover part preserves $\pi$ (zero weighted divergence) and the added Ornstein-Uhlenbeck term $-\gamma\xi\,dt + \sqrt{2\gamma k_B T/\mu_\xi}\,dW$ preserves the Gaussian factor $e^{-\beta\mu_\xi\xi^2/2}$ while not involving $(q,p)$. Under (a), Hormander's theorem gives smooth transition densities and smooth densities for any invariant measure; under (b), the Stroock-Varadhan support theorem shows any two ergodic invariant measures have overlapping supports, so they coincide, and Birkhoff's theorem gives the time-average statement. For the harmonic oscillator, one computes the brackets $[\partial_\xi, X_0] = -p\,\partial_p - \gamma\partial_\xi$ and further brackets with the drift $X_0$ to verify (a), including the degenerate set $p = 0$, and constructs explicit controls for (b). Prerequisites include Hormander's theorem for diffusions, the support theorem, and uniqueness of invariant measures for strong Feller irreducible processes.

## Sources

- [B. Leimkuhler, E. Noorizadeh, F. Theil, A gentle stochastic thermostat for molecular dynamics, J. Stat. Phys. 135 (2009) 261-277](https://doi.org/10.1007/s10955-009-9734-0)
