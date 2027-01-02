# The stationary log-wealth density is double exponential

*Log wealth with idiosyncratic returns and random lifetimes* is the following model. A unit measure of agents die at Poisson rate $\delta > 0$, and each one who dies is replaced by a newborn with log wealth $x_0 \in \mathbb R$. While alive, an agent's log wealth $x$ follows a Brownian motion with drift $a_0 \in \mathbb R$ and volatility $b_0 > 0$, $dx = a_0\, dt + b_0\, dB$. Write

$$\Gamma(s) = \tfrac12 b_0^2 s^2 - a_0 s - \delta.$$

A *stationary density of log wealth* is a probability density $f$ on $\mathbb R$ that is continuous, twice continuously differentiable on $\mathbb R \setminus \{x_0\}$ with one-sided derivatives at $x_0$, and satisfies

$$\tfrac12 b_0^2 f''(x) - a_0 f'(x) - \delta f(x) = 0 \quad (x \neq x_0), \qquad \tfrac12 b_0^2 \bigl( f'(x_0^+) - f'(x_0^-) \bigr) = -\delta.$$

These are the stationary Kolmogorov forward equation away from $x_0$ and the jump in the derivative that the reinjection of newborns at $x_0$ produces.

**Proposition.** For log wealth with idiosyncratic returns and random lifetimes, the quadratic $\Gamma$ has one positive root $\varphi_1$ and one negative root $\varphi_2$, and the unique stationary density of log wealth is

$$f(x) = \begin{cases} \bar c\, e^{\varphi_1 (x - x_0)}, & x \le x_0, \\ \bar c\, e^{\varphi_2 (x - x_0)}, & x \ge x_0, \end{cases} \qquad \bar c = \frac{\varphi_1 \varphi_2}{\varphi_2 - \varphi_1} > 0.$$

## Sources
- K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality", *Journal of Monetary Economics* 94:60–78, 2018, <https://doi.org/10.1016/j.jmoneco.2017.11.008> (version read: the typeset journal article): Section 2, the demographics (death at rate $\delta$, replacement with wealth $w_0$); Section 4.1, the forward equation (4.14) with $\varepsilon = 0$, where the log-wealth coefficients are constant, the quadratic (4.16), and Proposition 4.2 with (4.18) and its sketched proof by Laplace transforms. The source sketches the proof; this page proves it directly from the forward equation and states $\bar c$ explicitly, where the source leaves the constants of integration to continuity and the adding-up constraint. The source states (4.14) with a Dirac source $\delta \zeta_0$ at $x_0$; this page writes its stationary form as the two conditions above, the meaning of that equation for a density that is smooth away from $x_0$. The robust case $\varepsilon > 0$, with wealth-dependent coefficients, is not stated here.
