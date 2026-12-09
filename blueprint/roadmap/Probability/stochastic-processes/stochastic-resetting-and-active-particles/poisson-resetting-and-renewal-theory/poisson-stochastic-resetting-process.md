# Stochastic process under Poisson resetting

A stochastic process under Poisson resetting at rate $r > 0$ evolves according to a base process between arrivals of an independent rate-$r$ Poisson clock and instantaneously restarts from a fixed resetting state $x_r$ at each arrival epoch.

Let $E$ be a Polish state space, let $x_0, x_r \in E$, and let $r > 0$. Suppose $(\mathbb{P}_x)_{x \in E}$ is a time-homogeneous family of laws of a càdlàg stochastic process on $E$, and let $0 = \tau_0 < \tau_1 < \tau_2 < \dots$ be the arrival times of an independent Poisson process $(N_t)_{t \ge 0}$ of rate $r > 0$ (so the inter-reset durations $\Delta_k = \tau_k - \tau_{k-1}$ are i.i.d. $\operatorname{Exp}(r)$). Given mutually independent copies $X^{(0)}$ started at $x_0$ and $(X^{(k)})_{k \ge 1}$ started at $x_r$, all independent of $(N_t)_{t \ge 0}$, the **process with Poisson resetting to $x_r$ at rate $r$** is the càdlàg process $(X_t^{(r)})_{t \ge 0}$ defined by

$$
X_t^{(r)} = X_{t - \tau_{N_t}}^{(N_t)} \qquad (t \ge 0).
$$

Equivalently, on each renewal interval $[\tau_k, \tau_{k+1})$, $X^{(r)}$ executes an independent run of the base process from $x_0$ (for $k = 0$) or $x_r$ (for $k \ge 1$), and jumps instantaneously to $x_r$ at each epoch $\tau_k$ ($k \ge 1$). For an absorbing target set $A \subset E$ with $x_0, x_r \notin A$, the **first-passage time under resetting** is $T_r = \inf\{t \ge 0 : X_t^{(r)} \in A\}$.

## Depends on

- [Exponential interarrival times of a Poisson process](../../../point-processes/poisson-processes/has-law-interarrival.md)
- [Renewal processes](../../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [Exponential interarrival times of a Poisson process](../../../point-processes/poisson-processes/has-law-interarrival.md)
- [Renewal processes](../../../point-processes/renewal-processes/renewal-processes.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 2, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
