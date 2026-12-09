
# Comparative statics of power-law inequality

In the [entrepreneur model](entrepreneurs-with-geometric-brownian-productivity.md), with the [optimal effort](optimal-entrepreneurial-effort.md) $e^* = \Omega - \beta(\rho + \delta + \bar\delta)/\varphi > 0$ and the [Pareto exponent](the-stationary-income-distribution-is-pareto.md) $\xi^*$, write

$$\tilde\mu = \varphi (1 - \tau) - \beta (\rho + \delta + \bar\delta) - \tfrac12 \sigma^2.$$

Then power-law inequality $\eta^* = 1/\xi^*$:

- strictly increases with $\varphi$;
- strictly decreases with $\tau$, $\beta$, $\delta$ and $\bar\delta$.

If $\tilde\mu > 0$, then $\xi^* \to \bar\delta/\tilde\mu$ as $\sigma \to 0$ with $\tilde\mu$ held fixed. The page assumes $\tilde\mu > 0$ for the limit; footnote 11 states $\eta^* \to \tilde\mu^*/\bar\delta$ as $\sigma^2 \to 0$.

## Depends on

- [Optimal entrepreneurial effort](optimal-entrepreneurial-effort.md)
- [The stationary income distribution is Pareto](the-stationary-income-distribution-is-pareto.md)

## Proof depends on

- [The stationary income distribution is Pareto](the-stationary-income-distribution-is-pareto.md): the formula for $\xi^*$.

With $\mu = \varphi e^*$, $\tilde\mu = \varphi e^* - \sigma^2/2$ equals the expression above. As a function of $(\tilde\mu, \bar\delta)$,

$$\frac{\partial \xi^*}{\partial \tilde\mu} = \frac{1}{\sigma^2}\Bigl(\frac{\tilde\mu}{\sqrt{\tilde\mu^2 + 2 \sigma^2 \bar\delta}} - 1\Bigr) < 0, \qquad \frac{\partial \xi^*}{\partial \bar\delta} = \frac{1}{\sqrt{\tilde\mu^2 + 2 \sigma^2 \bar\delta}} > 0.$$

The parameter $\tilde\mu$ increases with $\varphi$, because $1 - \tau > 0$, and decreases with $\tau$, $\beta$, $\delta$ and $\bar\delta$. A larger $\bar\delta$ also raises $\xi^*$ directly. Since $\eta^* = 1/\xi^*$, the signs follow. For the limit,

$$\sqrt{\tilde\mu^2 + 2\sigma^2 \bar\delta} = \tilde\mu + \sigma^2 \bar\delta/\tilde\mu + O(\sigma^4)$$

when $\tilde\mu > 0$, so $\xi^* = \bar\delta/\tilde\mu + O(\sigma^2)$.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.B, the comparative statics after Proposition 2 (p. 1801), and footnote 11 for the limit as $\sigma \to 0$. The effect of $\sigma^2$ itself, discussed in the footnote, is not stated here.
