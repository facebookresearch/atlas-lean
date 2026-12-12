# Canonical Sampling by Stochastic Velocity Rescaling

Rescaling all velocities so that the kinetic energy follows a square-root diffusion with gamma-distributed stationary law preserves the canonical distribution; combined with Hamiltonian dynamics it leaves the canonical ensemble invariant.

Let $N_f \ge 1$ be the number of momentum degrees of freedom, $M$ a constant symmetric positive-definite $N_f \times N_f$ matrix, $V \in C^2(\mathbb{R}^{N_f})$ with $\int e^{-\beta V}dq < \infty$, $T > 0$, $\beta = 1/(k_B T)$, relaxation time $\tau > 0$, $K(p) = \frac{1}{2}p\cdot M^{-1}p$, $H = K + V$, and target kinetic energy $K_0 = \frac{N_f k_B T}{2}$. Consider the one-dimensional stochastic differential equation on $(0,\infty)$

$$
dK_t = \frac{K_0 - K_t}{\tau}\, dt + 2\sqrt{\frac{K_t K_0}{N_f \tau}}\, dW_t .
$$

1. The gamma density $P(K) = \frac{\beta^{N_f/2}}{\Gamma(N_f/2)} K^{N_f/2 - 1} e^{-\beta K}$ on $(0,\infty)$ has zero probability flux for this diffusion and is its stationary law; for $N_f \ge 2$ the solution started at $K_0 > 0$ never reaches $0$.
2. Define the velocity-rescaling move at fixed $q$ by $p \mapsto \alpha p$ with $\alpha = \sqrt{K'/K(p)}$, where $K'$ is the value at a fixed time $s > 0$ of this diffusion started from $K(p)$; it preserves the direction $p/\sqrt{K(p)}$. If $N_f \ge 2$, then for every fixed $q$ the move preserves the Maxwell distribution with density proportional to $e^{-\beta K(p)}$.
3. Consequently the stochastic velocity rescaling thermostat, whose generator is the sum of the Liouville operator of $H$ and the generator of the rescaling move, leaves the canonical measure $Z^{-1}e^{-\beta H(q,p)}dq\,dp$ invariant, and the effective energy $\tilde H(t) = H(q_t,p_t) - \int_0^t dK^{\mathrm{th}}_s$, where $dK^{\mathrm{th}}$ is the kinetic-energy increment produced by the rescaling, is constant along exact trajectories.

## Context

Stochastic velocity rescaling is a widely used molecular dynamics thermostat that corrects the non-canonical Berendsen scheme while keeping its smooth, global action on velocities. The conserved effective energy makes integration errors visible in practice.

## Depends on

None.

## Proof depends on

None.

## Expansion

With diffusion coefficient $D(K) = \frac{1}{2}\cdot\frac{4KK_0}{N_f\tau} = \frac{k_B T}{\tau}K$, the zero-flux condition $\frac{K_0 - K}{\tau}P = \frac{d}{dK}(DP)$ holds for the gamma density by direct differentiation. The equation is a Cox-Ingersoll-Ross process whose Feller condition $2K_0/\tau \ge 4K_0/(N_f\tau)$ is equivalent to $N_f \ge 2$, giving non-attainment of zero. For a Gaussian vector in mass-weighted coordinates, the kinetic energy $K$ is $\mathrm{Gamma}(N_f/2, k_B T)$ and is independent of the direction $p/\sqrt{K(p)}$, which is uniform on the ellipsoid $K = 1$; a move that preserves the direction and the gamma law of $K$ therefore preserves the Maxwell distribution. Invariance of the canonical measure follows because both generator parts annihilate it in the adjoint sense, and the constancy of $\tilde H$ is immediate from energy conservation of the Hamiltonian part. Prerequisites include Feller boundary classification, polar decomposition of Gaussian vectors, and stationarity for generators that are sums of invariant parts.

## Sources

- [G. Bussi, D. Donadio, M. Parrinello, Canonical sampling through velocity rescaling, J. Chem. Phys. 126 (2007) 014101](https://doi.org/10.1063/1.2408420)
