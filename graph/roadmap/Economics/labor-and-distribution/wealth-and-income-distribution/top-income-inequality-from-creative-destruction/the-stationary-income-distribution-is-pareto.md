# The stationary income distribution is Pareto

In the model of entrepreneurs with geometric
Brownian productivity, take a constant effort $e$, write $\mu = \varphi e$ and
$\tilde\mu = \mu - \tfrac12 \sigma^2$, and let

$$\xi^* = -\frac{\tilde\mu}{\sigma^2} + \sqrt{\frac{\tilde\mu^2}{\sigma^4}
  + \frac{2 \bar\delta}{\sigma^2}}.$$

Then $\xi^* > 0$; the density $f(x) = \xi^* x_0^{\xi^*} x^{-\xi^* - 1}$ on $(x_0, \infty)$ is a
stationary density of human capital; its tail is

$$\mathbb P(x > y) = \int_y^\infty f(x)\, dx = \Bigl(\frac{y}{x_0}\Bigr)^{-\xi^*}
  \qquad (y \ge x_0);$$

and its power-law inequality is $\eta^* = 1/\xi^*$.

## Sources

- derived here, for Proposition 2 of C. I. Jones and J. Kim, "A Schumpeterian Model of Top Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in the published article as posted by C. I. Jones), Section IV.B, (16) and (17) (p. 1801), which is stated there for the stationary distribution of (15), without the flux condition at $x_0$.
