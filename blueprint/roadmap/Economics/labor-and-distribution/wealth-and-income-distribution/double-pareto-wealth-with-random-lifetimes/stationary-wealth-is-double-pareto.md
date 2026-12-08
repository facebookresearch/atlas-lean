
# Stationary wealth is double Pareto

If log wealth has [the double exponential stationary density](the-stationary-log-wealth-density-is-double-exponential.md) with roots $\varphi_1 > 0 > \varphi_2$ and peak $\bar c$ at $x_0$, then wealth $w = e^x$ has density

$$g(w) = \begin{cases} c_1\, w^{\varphi_1 - 1}, & 0 < w \le w_0, \\ c_2\, w^{\varphi_2 - 1}, & w \ge w_0, \end{cases} \qquad w_0 = e^{x_0},\quad c_1 = \bar c\, w_0^{-\varphi_1},\quad c_2 = \bar c\, w_0^{-\varphi_2},$$

a double Pareto distribution with upper tail exponent $-\varphi_2$. Mean wealth is finite if and only if $\varphi_2 < -1$.

## Depends on

- [The stationary log-wealth density is double exponential](the-stationary-log-wealth-density-is-double-exponential.md)

## Proof depends on

- [The stationary log-wealth density is double exponential](the-stationary-log-wealth-density-is-double-exponential.md): the density of log wealth.

The map $x \mapsto e^x$ is a smooth increasing bijection onto $(0, \infty)$ with inverse $\log$, so the density of $w$ is $g(w) = f(\log w)/w$; substituting $f$ gives the two branches. The mean $\int_0^\infty w\, g(w)\, dw$ has the finite lower part $c_1 w_0^{1 + \varphi_1}/(1 + \varphi_1)$ and the upper part $\int_{w_0}^\infty c_2 w^{\varphi_2}\, dw$, which is finite exactly when $\varphi_2 < -1$.

## Sources
- K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality", *Journal of Monetary Economics* 94:60–78, 2018, <https://doi.org/10.1016/j.jmoneco.2017.11.008> (version read: the typeset journal article): Section 4.1, Corollary 4.3 with (4.19), and the discussion after it of the restriction $|\varphi_2| > 1$ for finite mean wealth.
