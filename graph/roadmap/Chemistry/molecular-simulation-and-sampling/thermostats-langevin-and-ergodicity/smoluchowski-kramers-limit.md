# Smoluchowski-Kramers Zero-Mass Limit of Langevin Dynamics

As the mass tends to zero with fixed friction, the position process of Langevin dynamics converges uniformly on compact time intervals, in probability, to the overdamped Smoluchowski diffusion; equivalently the high-friction limit with rescaled time gives Brownian dynamics.

Let $d \ge 1$, $\gamma > 0$, $k_B T > 0$, and $V \in C^1(\mathbb{R}^d)$ with $\nabla V$ globally Lipschitz. Fix $q_0, p_0 \in \mathbb{R}^d$ and a standard $d$-dimensional Brownian motion $W$. For $m > 0$ let $q^m$ solve

$$
m\,\ddot q^m = -\nabla V(q^m) - \gamma\,\dot q^m + \sqrt{2\gamma k_B T}\,\dot W, \qquad q^m(0) = q_0, \qquad \dot q^m(0) = p_0,
$$

understood as the system $dq^m = v^m dt$, $m\,dv^m = (-\nabla V(q^m) - \gamma v^m)dt + \sqrt{2\gamma k_B T}\,dW$. Let $q$ solve the Smoluchowski equation

$$
\gamma\, dq = -\nabla V(q)\, dt + \sqrt{2\gamma k_B T}\, dW, \qquad q(0) = q_0 .
$$

Then for every $T_0 > 0$ and $\delta > 0$,

$$
\lim_{m\to 0}\ \mathbb{P}\!\left(\sup_{0\le t\le T_0}|q^m(t) - q(t)| > \delta\right) = 0 .
$$

Equivalently, for unit mass and friction $\gamma$, if $\tilde q^\gamma$ solves $\ddot{\tilde q} = -\nabla V(\tilde q) - \gamma\dot{\tilde q} + \sqrt{2\gamma k_B T}\,\dot W$ with $\tilde q(0) = q_0$, $\dot{\tilde q}(0) = p_0$, then as $\gamma\to\infty$ the rescaled processes $t \mapsto \tilde q^\gamma(\gamma t)$ converge in law on $C([0,T_0];\mathbb{R}^d)$ to the solution of $dQ = -\nabla V(Q)\,dt + \sqrt{2k_BT}\,dB$, $Q(0) = q_0$, with $B$ a standard Brownian motion.

## Context

This limit justifies Brownian (overdamped Langevin) dynamics as the model for molecules in solution when inertia is negligible, and it links the Langevin thermostat to the Smoluchowski equation used in reaction-rate theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrating the momentum equation gives $\gamma q^m(t) = \gamma q_0 - \int_0^t\nabla V(q^m(s))\,ds + \sqrt{2\gamma k_B T}\,W(t) - m(v^m(t) - p_0)$, and subtracting the integral form of the limit equation, Gronwall's inequality with the Lipschitz constant of $\nabla V$ gives $\sup_{t\le T_0}|q^m - q| \le C(m\sup_{t\le T_0}|v^m(t)| + m|p_0|)$. The velocity is an Ornstein-Uhlenbeck-type process with relaxation time $m/\gamma$ and forcing of linear growth, and a maximal inequality for such processes shows $m\sup_{t\le T_0}|v^m(t)| \to 0$ in probability, at rate of order $\sqrt{m\log(1/m)}$. The high-friction statement reduces to the zero-mass one by the time change $Q(t) = \tilde q(\gamma t)$, which turns the equation into the case of mass $\gamma^{-2}$ and unit friction driven by the Brownian motion $B(t) = \gamma^{-1/2}W(\gamma t)$. Prerequisites include strong existence for SDEs with Lipschitz drift, Gronwall's inequality for path functionals, and maximal inequalities for Ornstein-Uhlenbeck processes.

## Sources

- [M. Freidlin, Some remarks on the Smoluchowski-Kramers approximation, J. Stat. Phys. 117 (2004) 617-634](https://doi.org/10.1007/s10955-004-2273-9)
- [G. A. Pavliotis, Stochastic Processes and Applications, Springer (2014), Ch. 6](https://doi.org/10.1007/978-1-4939-1323-7)
