# Cristiani–Piccoli–Tosin multiscale measure-valued crowd model

The Cristiani–Piccoli–Tosin multiscale crowd model describes a crowd by one positive measure $\mu_t = \theta m_t + (1 - \theta) M_t$, mixing an atomic part for individually tracked pedestrians with an absolutely continuous part for the density, transported by a desired velocity plus a nonlocal interaction velocity.

Let $d \ge 1$ and $T > 0$. Let $v_{\mathrm{des}} : \mathbb{R}^d \to \mathbb{R}^d$ be a given **desired velocity**, independent of the crowd. Let $f : [0, \infty) \to \mathbb{R}$ be a function with compact support and $g : [-\pi, \pi] \to [0, 1]$ a function weighting angles. For a positive measure $\mu$ on $\mathbb{R}^d$ define the **interaction velocity** and the **velocity field**

$$
\nu[\mu]\,(x) = \int_{\mathbb{R}^d \setminus \{x\}} f(|y - x|)\, g(\alpha_{xy})\, \frac{y - x}{|y - x|}\, d\mu(y), \qquad v[\mu]\,(x) = v_{\mathrm{des}}(x) + \nu[\mu]\,(x),
$$

where $\alpha_{xy} \in [-\pi, \pi]$ is the angle between the vectors $y - x$ and $v_{\mathrm{des}}(x)$.

Fix $N \ge 1$ and a coupling parameter $\theta \in [0, 1]$. The **multiscale crowd model** is the continuity equation $\partial_t \mu_t + \nabla \cdot (\mu_t\, v[\mu_t]) = 0$ on $[0, T]$, in the weak sense of the page on the measure-valued continuity equation (with $v(t, x) = v[\mu_t]\,(x)$), for measures of the form

$$
\mu_t = \theta\, m_t + (1 - \theta)\, M_t, \qquad m_t = \sum_{j=1}^N \delta_{P_j(t)}, \qquad dM_t(x) = \rho(t, x)\, dx,
$$

with pedestrian positions $P_1(t), \dots, P_N(t) \in \mathbb{R}^d$ and a density $\rho(t, \cdot) \ge 0$. The case $\theta = 1$ is the purely microscopic model, in which the equation reduces to the system $\dot{P}_j(t) = v[\mu_t]\,(P_j(t))$, $j = 1, \dots, N$; the case $\theta = 0$ is the purely macroscopic model, the weak form of $\partial_t \rho + \nabla \cdot (\rho\, v[\mu_t]) = 0$.

## Depends on

- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)

## Proof depends on

- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)

## Sources

- [E. Cristiani, B. Piccoli, and A. Tosin, Multiscale modeling of granular flows with application to crowd dynamics, *Multiscale Model. Simul.* 9 (2011), 155–182](https://doi.org/10.1137/100797515), Section 2, eqs. (1)–(4) and (6), and Section 3, eqs. (10), (13) and (14) (numbering of arXiv:1006.0694v1).
