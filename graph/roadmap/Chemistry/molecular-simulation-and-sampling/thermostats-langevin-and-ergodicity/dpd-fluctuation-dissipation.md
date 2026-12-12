# Espanol-Warren Fluctuation-Dissipation Theorem for Dissipative Particle Dynamics

Dissipative particle dynamics has the canonical Gibbs density as a stationary solution of its Fokker-Planck equation if and only if the dissipative and random weight functions and amplitudes obey a fluctuation-dissipation relation; its pairwise forces conserve total momentum.

Let $N \ge 2$ particles have positions $r_i \in \mathbb{R}^3$, momenta $p_i \in \mathbb{R}^3$, masses $m_i > 0$ and velocities $v_i = p_i/m_i$. Let $U(r) = \sum_{i<j}\phi(|r_i - r_j|)$ with $\phi \in C^1((0,\infty))$, temperature $T > 0$, $\beta = 1/(k_B T)$, friction $\gamma > 0$, noise amplitude $\sigma > 0$, and continuous weight functions $w_D, w_R : (0,\infty) \to [0,\infty)$. On configurations with pairwise distinct positions write $r_{ij} = |r_i - r_j|$, $e_{ij} = (r_i - r_j)/r_{ij}$, and $v_{ij} = v_i - v_j$. DPD is the system of stochastic differential equations

$$
dr_i = v_i\, dt, \qquad dp_i = -\nabla_{r_i}U(r)\, dt - \sum_{j\ne i}\gamma\, w_D(r_{ij})\,(e_{ij}\cdot v_{ij})\, e_{ij}\, dt + \sum_{j \ne i}\sigma\, w_R(r_{ij})\, e_{ij}\, dW_{ij},
$$

where $\{W_{ij}\}_{i<j}$ are independent scalar Brownian motions and $W_{ji} = W_{ij}$; since the noise coefficients depend only on positions, Ito and Stratonovich interpretations coincide. Let $\mathcal{L}^*$ denote its Fokker-Planck operator and $\rho_{\mathrm{eq}}(r,p) = \exp\left(-\beta\left(\sum_i \frac{|p_i|^2}{2m_i} + U(r)\right)\right)$.

Then $\mathcal{L}^*\rho_{\mathrm{eq}} = 0$ on all configurations with distinct positions if and only if

$$
\gamma\, w_D(r) = \frac{\sigma^2}{2 k_B T}\, w_R(r)^2 \qquad \text{for all } r > 0 .
$$

In particular, under the normalization $w_D = w_R^2$ (with $w_R \not\equiv 0$), the Gibbs density is stationary exactly when $\sigma^2 = 2\gamma k_B T$. Moreover the total momentum $P = \sum_i p_i$ satisfies $dP = 0$ almost surely for any weights.

## Context

DPD is a mesoscale thermostat in which friction and noise act along interparticle lines, so it conserves momentum and preserves hydrodynamics, unlike Langevin dynamics. The fluctuation-dissipation relation fixes how its friction and noise must be balanced to sample the canonical ensemble.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Hamiltonian part of $\mathcal{L}^*$ annihilates $\rho_{\mathrm{eq}}$ by Liouville's theorem. For each pair, the dissipative-plus-noise part acting on $\rho_{\mathrm{eq}}$ equals $c_{ij}\,\rho_{\mathrm{eq}}\,\left[(m_i^{-1} + m_j^{-1}) - \beta (e_{ij}\cdot v_{ij})^2\right]$ with $c_{ij} = \gamma w_D(r_{ij}) - \frac{\beta\sigma^2}{2} w_R(r_{ij})^2$, using $e_{ij}\cdot(\nabla_{p_i} - \nabla_{p_j})\rho_{\mathrm{eq}} = -\beta(e_{ij}\cdot v_{ij})\rho_{\mathrm{eq}}$; this gives sufficiency. For necessity, the sum over pairs vanishes for all momenta only if the quadratic form $\sum_{i<j}c_{ij}(e_{ij}\cdot v_{ij})^2$ vanishes identically, and the coefficient of the cross terms between $v_i$ and $v_j$ isolates $c_{ij}e_{ij}\otimes e_{ij}$, forcing $c_{ij} = 0$ at every attainable distance. Momentum conservation follows from $e_{ji} = -e_{ij}$, $W_{ji} = W_{ij}$ and Newton's third law for the pair potential. Prerequisites include the Fokker-Planck equation for SDEs with position-dependent noise and Liouville's theorem.

## Sources

- [P. Espanol, P. Warren, Statistical mechanics of dissipative particle dynamics, Europhys. Lett. 30 (1995) 191-196](https://doi.org/10.1209/0295-5075/30/4/001)
