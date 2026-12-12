# Canonical Invariant Measure of Nose-Hoover Dynamics

The Nose-Hoover equations preserve the extended canonical density $\exp(-\beta(H + Q\xi^2/2))$, so whenever the flow is ergodic its time averages of phase-space observables equal canonical averages at the thermostat temperature.

Let $n \ge 1$, let $M$ be a constant symmetric positive-definite $n\times n$ mass matrix, let $V \in C^2(\mathbb{R}^n)$ with $\int_{\mathbb{R}^n} e^{-\beta V(q)}\, dq < \infty$, let $k_B T > 0$, $\beta = 1/(k_B T)$, and $Q > 0$. With $H(q,p) = \frac{1}{2} p \cdot M^{-1} p + V(q)$, the Nose-Hoover vector field $F$ on $\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}$ is

$$
\dot q = M^{-1} p, \qquad \dot p = -\nabla V(q) - \xi p, \qquad \dot \xi = \frac{1}{Q}\left( p\cdot M^{-1} p - n k_B T \right).
$$

Assume the flow $\phi_t$ of $F$ exists for all $t \in \mathbb{R}$ (for instance if $\nabla V$ is globally Lipschitz). Let

$$
\rho(q,p,\xi) = \exp\!\left(-\beta\left(H(q,p) + \frac{Q\xi^2}{2}\right)\right)
$$

and $\mu = Z^{-1}\rho\, dq\, dp\, d\xi$ with $Z = \int \rho < \infty$. Then $\nabla\cdot(\rho F) = 0$ pointwise, and consequently $\mu$ is invariant under $\phi_t$ for every $t$. If moreover $\phi_t$ is ergodic with respect to $\mu$, then for every $\varphi \in L^1(\mu)$ depending only on $(q,p)$ and for $\mu$-almost every initial condition $x$,

$$
\lim_{T\to\infty} \frac{1}{T}\int_0^T \varphi(\phi_t(x)) \, dt = \frac{\int \varphi(q,p)\, e^{-\beta H(q,p)}\, dq\, dp}{\int e^{-\beta H(q,p)}\, dq\, dp} .
$$

## Context

Nose-Hoover dynamics is the standard deterministic thermostat for canonical molecular dynamics. This identity is the reason it targets the canonical ensemble, while the ergodicity hypothesis is genuinely needed and can fail, for example in the presence of extra conserved quantities or for the harmonic oscillator.

## Depends on

None.

## Proof depends on

None.

## Expansion

Compute $\nabla\cdot F = -n\xi$, since only $\dot p = -\xi p$ has nonzero divergence in its own variables. Compute $F\cdot\nabla\log\rho = -\beta\left(\nabla V\cdot M^{-1}p + M^{-1}p\cdot(-\nabla V - \xi p) + \xi\,(p\cdot M^{-1}p - n k_B T)\right) = n\xi$, so $\nabla\cdot(\rho F) = \rho\,(F\cdot\nabla\log\rho + \nabla\cdot F) = 0$. The Liouville transport theorem, that a $C^1$ flow preserves the measure $\rho\, dx$ exactly when $\nabla\cdot(\rho F) = 0$, gives invariance. The time-average statement follows from Birkhoff's ergodic theorem for flows and Fubini's theorem, integrating out the Gaussian factor in $\xi$. Prerequisites include the Liouville theorem for weighted volume forms of $C^1$ flows and the continuous-time Birkhoff ergodic theorem.

## Sources

- [S. Nose, A unified formulation of the constant temperature molecular dynamics methods, J. Chem. Phys. 81 (1984) 511-519](https://doi.org/10.1063/1.447334)
- [W. G. Hoover, Canonical dynamics: Equilibrium phase-space distributions, Phys. Rev. A 31 (1985) 1695-1697](https://doi.org/10.1103/PhysRevA.31.1695)
