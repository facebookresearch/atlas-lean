
# Log wealth with idiosyncratic returns and random lifetimes

A unit measure of agents die at Poisson rate $\delta > 0$, and each one who dies is replaced by a newborn with log wealth $x_0 \in \mathbb R$. While alive, an agent's log wealth $x$ follows a Brownian motion with drift $a_0 \in \mathbb R$ and volatility $b_0 > 0$, $dx = a_0\, dt + b_0\, dB$. Write

$$\Gamma(s) = \tfrac12 b_0^2 s^2 - a_0 s - \delta.$$

A *stationary density of log wealth* is a probability density $f$ on $\mathbb R$ that is continuous, twice continuously differentiable on $\mathbb R \setminus \{x_0\}$ with one-sided derivatives at $x_0$, and satisfies

$$\tfrac12 b_0^2 f''(x) - a_0 f'(x) - \delta f(x) = 0 \quad (x \neq x_0), \qquad \tfrac12 b_0^2 \bigl( f'(x_0^+) - f'(x_0^-) \bigr) = -\delta.$$

These are the stationary Kolmogorov forward equation away from $x_0$ and the jump in the derivative that the reinjection of newborns at $x_0$ produces.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real functions and their derivatives; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality", *Journal of Monetary Economics* 94:60–78, 2018, <https://doi.org/10.1016/j.jmoneco.2017.11.008> (version read: the typeset journal article): Section 2, the demographics (death at rate $\delta$, replacement with wealth $w_0$), and Section 4.1, the forward equation (4.14) with $\varepsilon = 0$, where the log-wealth coefficients are constant, and the quadratic (4.16). The source states (4.14) with a Dirac source $\delta \zeta_0$ at $x_0$; this page writes its stationary form as the two conditions above, the meaning of that equation for a density that is smooth away from $x_0$. The robust case $\varepsilon > 0$, with wealth-dependent coefficients, is not stated here.
