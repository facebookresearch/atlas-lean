# Ergodicity of the Andersen Thermostat

Hamiltonian dynamics interrupted by Poisson-timed resampling of particle velocities from the Maxwell-Boltzmann law has the canonical distribution as unique invariant measure and converges to it geometrically; its velocity-Verlet discretization is likewise ergodic with an invariant measure close to canonical.

Let $N \ge 1$ particles move in a periodic box, with positions $q = (q_1,\dots,q_N) \in \mathbb{T}^{dN}$, $\mathbb{T} = \mathbb{R}/L\mathbb{Z}$, $L > 0$, momenta $p = (p_1,\dots,p_N) \in \mathbb{R}^{dN}$, masses $m_i > 0$, potential $V \in C^\infty(\mathbb{T}^{dN})$, $H(q,p) = \sum_i \frac{|p_i|^2}{2m_i} + V(q)$, temperature $T > 0$, $\beta = 1/(k_B T)$, and collision rate $\nu > 0$. Andersen dynamics is the piecewise-deterministic Markov process that follows the Hamiltonian flow of $H$ between events, where each particle $i$ carries an independent Poisson clock of rate $\nu$, and at each ring of clock $i$ the momentum $p_i$ is replaced by an independent sample from $N(0, m_i k_B T\, I_d)$.

Let $\mu(dq\,dp) = Z^{-1} e^{-\beta H(q,p)}\, dq\, dp$. Then:

1. $\mu$ is invariant for Andersen dynamics, and it is the unique invariant probability measure;
2. the process is geometrically ergodic: there are $\rho \in (0,1)$ and a function $C : \mathbb{T}^{dN}\times\mathbb{R}^{dN} \to [0,\infty)$ such that $\|\mathrm{Law}(q_t, p_t) - \mu\|_{TV} \le C(q_0,p_0)\,\rho^t$ for all $t \ge 0$ and all initial conditions $(q_0,p_0)$;
3. for the discretization in which each step of size $\Delta t > 0$ applies one velocity-Verlet step for $H$ followed by resampling of each $p_i$ independently with probability $1 - e^{-\nu\Delta t}$, there is $\Delta t_0 > 0$ such that for $0 < \Delta t < \Delta t_0$ the chain has a unique invariant probability measure $\mu_{\Delta t}$, is geometrically ergodic, and $\mu_{\Delta t} \to \mu$ as $\Delta t \to 0$, with weak-error bounds for smooth observables that are polynomial in $\Delta t$.

## Context

The Andersen thermostat was one of the first methods for canonical molecular dynamics and is the simplest example of a piecewise-deterministic sampler. This theorem provides its rigorous ergodic theory and justifies its time-discretized implementation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Invariance follows by writing the generator as the Liouville operator of $H$, which annihilates $e^{-\beta H}$ in the adjoint sense, plus $\nu\sum_i(\Pi_i - I)$ where $\Pi_i$ averages $p_i$ against its Maxwellian, which preserves $\mu$ exactly. Geometric ergodicity uses a Lyapunov function in the kinetic energy, which is pulled back toward its thermal value by resampling, together with a minorization on sublevel sets: after all particles have been resampled at least once, the distribution of momenta has a positive density, and over a short Hamiltonian flow the positions acquire a positive density on the compact torus. Harris's theorem combines the two. For the discretization, the same Lyapunov-minorization structure holds uniformly for small $\Delta t$, and a comparison of one-step generators gives the convergence of $\mu_{\Delta t}$. Prerequisites include piecewise-deterministic Markov processes, Harris's theorem in continuous time, and perturbation bounds for invariant measures of geometrically ergodic chains.

## Sources

- [W. E, D. Li, The Andersen thermostat in molecular dynamics, Commun. Pure Appl. Math. 61 (2008) 96-136](https://doi.org/10.1002/cpa.20198)
- [H. C. Andersen, Molecular dynamics simulations at constant pressure and/or temperature, J. Chem. Phys. 72 (1980) 2384-2393](https://doi.org/10.1063/1.439486)
