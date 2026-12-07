# Landau-like expansion and first-order resetting phase transition

Expanding $\mathbb{E}[T_r]$ to second order in $r$ yields a Landau-like classification of resetting transitions, proving that the optimal resetting rate $r^*$ can jump discontinuously from $0$ to a positive value even when $\mathrm{CV}^2 < 1$.

Let $T_0 > 0$ have finite third moment $m_3 = \mathbb{E}[T_0^3] < \infty$, with $m_1 = \mathbb{E}[T_0] > 0$ and $m_2 = \mathbb{E}[T_0^2]$. Then as $r \to 0^+$, the mean first-passage time under identical Poisson resetting obeys the second-order expansion

$$
\mathbb{E}[T_r] = m_1 + a_1 r + a_2 r^2 + o(r^2), \qquad a_1 = \frac{m_1^2}{2}\bigl(1 - \mathrm{CV}^2\bigr), \qquad a_2 = \frac{m_3}{6} - m_1 m_2 + m_1^3.
$$

**Continuous (second-order) transition.** Along a smooth one-parameter family crossing $a_1 = 0$ ($\mathrm{CV}^2 = 1$) with $a_2 > 0$ (and locally uniform $o(r^2)$ remainder), the local minimizer $r^* > 0$ bifurcates continuously from $r^* = 0$ (for example, 1D Brownian motion with constant drift $v > 0$ towards an absorbing target at distance $x_0$, where $\mathrm{CV}^2 = 2D / (v x_0)$ crosses $1$ at $v x_0 / D = 2$, i.e., Péclet number $v x_0 / (2D) = 1$ in Ray–Mondal–Reuveni's convention).

**First-order (discontinuous) transition.** Whenever a one-parameter family exhibits $a_1 > 0$ ($\mathrm{CV}^2 < 1$, so $r = 0$ is a strict local minimum) while an interior minimum $r^* > 0$ crosses below $m_1$ — which occurs locally near a point with $a_1 = 0$, $a_2 < 0$ under a locally uniform $o(r^2)$ remainder, and explicitly for the two-point completion time $\mathbb{P}(T_0 = 1) = p$, $\mathbb{P}(T_0 = 20) = 1 - p$ across $p_c \in (0.149, 0.150]$ where $\mathrm{CV}^2 \approx 0.156 < 1$ — the global minimizer $r^*$ jumps discontinuously from $0$ to $r_c^* > 0$. Thus $\mathrm{CV}^2 > 1$ is sufficient but not necessary for resetting to accelerate search.

## Remarks

A distinct first-order resetting transition occurs in 1D Lévy flights under resetting (where unreset $\mathrm{MFPT}(0) = +\infty$): as the initial target distance $x_0$ crosses a critical threshold $x_0^*$, the jointly optimal pair $(\mu^*, r^*)$ of Lévy stability index and resetting probability jumps discontinuously (Kuśmierz–Majumdar–Sabhapandit–Schehr 2014).

## Depends on

- [Coefficient-of-variation criterion for resetting advantage](coefficient-of-variation-criterion-for-resetting.md)

## Proof depends on

- [Coefficient-of-variation criterion for resetting advantage](coefficient-of-variation-criterion-for-resetting.md)
- [Universal mean first-passage time under Poisson resetting](general-mfpt-under-poisson-resetting.md)

## Sources

- A. Pal and V. V. Prasad, *Landau-like expansion for phase transitions in stochastic resetting*, Phys. Rev. E 99 (2019), 032123, Sections II–III, [APS](https://doi.org/10.1103/PhysRevE.99.032123).
- S. Ray, D. Mondal, and S. Reuveni, *Péclet number governs transition to acceleratory restart in drift-diffusion*, J. Phys. A: Math. Theor. 52 (2019), 255002, [IOP](https://doi.org/10.1088/1751-8121/ab1fcc).
- Ł. Kuśmierz, S. N. Majumdar, S. Sabhapandit, and G. Schehr, *First order transition for the optimal search time of Lévy flights with resetting*, Phys. Rev. Lett. 113 (2014), 220602, [APS](https://doi.org/10.1103/PhysRevLett.113.220602).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 4.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
