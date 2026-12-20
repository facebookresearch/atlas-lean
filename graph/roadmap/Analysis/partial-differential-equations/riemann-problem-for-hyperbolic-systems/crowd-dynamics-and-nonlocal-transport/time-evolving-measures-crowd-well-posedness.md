# Well-posedness of the Piccoli–Tosin discrete-time measure model of pedestrian flow

In the Piccoli–Tosin model of pedestrian flow by time-evolving measures, the crowd at step $n + 1$ is the pushforward of the crowd at step $n$ by a motion mapping; if the motion mappings do not squeeze Lebesgue-positive sets to null sets, densities are preserved, unique and mass-conserving.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded domain, and let $\mathcal{L}^d$ be Lebesgue measure. Given a time step $\Delta t > 0$ and velocity fields $v_n : \Omega \to \mathbb{R}^d$, the **motion mappings** are $\gamma_n(x) = x + v_n(x)\,\Delta t$, assumed to satisfy $\gamma_n(\Omega) \subseteq \Omega$. Starting from a positive measure $\mu_0$ on the Borel sets $\mathcal{B}(\Omega)$, the model is the recurrence

$$
\mu_{n+1} = (\gamma_n)_\# \mu_n, \qquad \text{that is,} \qquad \mu_{n+1}(E) = \mu_n\bigl(\gamma_n^{-1}(E)\bigr) \quad \text{for all } E \in \mathcal{B}(\Omega).
$$

Assume (**Assumption 1** of the source) that each $\gamma_n$ is Borel and that there is a constant $C > 0$, the same for all $n$, with $\mathcal{L}^d(\gamma_n^{-1}(E)) \le C\, \mathcal{L}^d(E)$ for all $E \in \mathcal{B}(\Omega)$.

**Theorem (Piccoli–Tosin).**

1. If $\mu_0$ is absolutely continuous with respect to $\mathcal{L}^d$, then so is $\mu_n$ for every $n > 0$.
2. For every $\rho_0 \in L^1(\Omega)$ with $\rho_0 \ge 0$ a.e. there is a unique sequence $\{\rho_n\}_{n > 0} \subset L^1(\Omega)$, $\rho_n \ge 0$ a.e., such that

    $$
    \int_\Omega \eta(x)\, \rho_{n+1}(x)\, dx = \int_\Omega \eta(\gamma_n(x))\, \rho_n(x)\, dx \qquad \text{for every bounded Borel } \eta : \Omega \to \mathbb{R} \text{ and every } n \ge 0,
    $$

    and $\|\rho_n\|_{L^1(\Omega)} = \|\rho_0\|_{L^1(\Omega)}$ for all $n > 0$. If moreover $\rho_0 \in L^\infty(\Omega)$, then $\rho_n \in L^\infty(\Omega)$ with $\|\rho_n\|_{L^\infty(\Omega)} \le C^n \|\rho_0\|_{L^\infty(\Omega)}$ for all $n > 0$.

## Depends on

- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)

## Proof depends on

- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)

## Sources

- [B. Piccoli and A. Tosin, Time-evolving measures and macroscopic modeling of pedestrian flow, *Arch. Ration. Mech. Anal.* 199 (2011), 707–738](https://doi.org/10.1007/s00205-010-0366-y), Section 2.1: eqs. (2.7)–(2.9) and (2.15), Assumption 1, Theorems 2 and 3 (numbering of arXiv:0811.3383v2).
