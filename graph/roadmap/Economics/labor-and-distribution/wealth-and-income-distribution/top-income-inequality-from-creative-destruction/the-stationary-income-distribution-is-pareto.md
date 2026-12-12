
# The stationary income distribution is Pareto

In the [entrepreneur model](entrepreneurs-with-geometric-brownian-productivity.md) with constant effort, let

$$\xi^* = -\frac{\tilde\mu}{\sigma^2} + \sqrt{\frac{\tilde\mu^2}{\sigma^4} + \frac{2 \bar\delta}{\sigma^2}} > 0, \qquad \tilde\mu = \mu - \tfrac12 \sigma^2.$$

Then the density $f(x) = \xi^* x_0^{\xi^*} x^{-\xi^* - 1}$ on $(x_0, \infty)$ is a stationary density, so that

$$\mathbb P(x > y) = \Bigl(\frac{y}{x_0}\Bigr)^{-\xi^*} \qquad (y \ge x_0),$$

and power-law inequality is $\eta^* = 1/\xi^*$.

## Depends on

- [Entrepreneurs with geometric Brownian productivity](entrepreneurs-with-geometric-brownian-productivity.md)

## Proof depends on

The proof is a computation with power functions; it cites no outside theorem.

*Forward equation.* For $f = C x^{-\xi - 1}$, $\frac{d}{dx}[\mu x f] = -\xi \mu f$ and $\frac{d^2}{dx^2}[\sigma^2 x^2 f] = \sigma^2 \xi (\xi - 1) f$. So the equation holds exactly when

$$\tfrac12 \sigma^2 \xi^2 + \tilde\mu\, \xi - \bar\delta = 0.$$

This quadratic has one positive root $\xi^*$ and one negative root $\xi_-$, since the product of the roots is $-2\bar\delta/\sigma^2 < 0$.

*Mass and flux.* With $C = \xi^* x_0^{\xi^*}$, the total mass is $1$. The flux is $J(x) = C x^{-\xi^*} (\tilde\mu + \tfrac12 \sigma^2 \xi^*)$, so $J(x_0^+) = \xi^* (\tilde\mu + \tfrac12 \sigma^2 \xi^*) = \bar\delta$ by the quadratic.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.B, Proposition 2 with (16) and (17) (p. 1801). The flux condition is written out on this page.
