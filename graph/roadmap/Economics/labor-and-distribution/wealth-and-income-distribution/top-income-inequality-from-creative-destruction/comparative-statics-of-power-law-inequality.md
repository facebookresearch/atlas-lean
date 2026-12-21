
# Comparative statics of power-law inequality

In the [entrepreneur model](entrepreneurs-with-geometric-brownian-productivity.md), with $\Omega = 1 - \tau$, the [optimal effort](optimal-entrepreneurial-effort.md) $e^* = \Omega - \beta(\rho + \delta + \bar\delta)/\varphi > 0$ and the [Pareto exponent](the-stationary-income-distribution-is-pareto.md) $\xi^*$, write

$$\tilde\mu = \varphi (1 - \tau) - \beta (\rho + \delta + \bar\delta) - \tfrac12 \sigma^2.$$

Then [power-law inequality](../../../not-yet-classified/jones-kim-entrepreneurs/is-power-law-inequality.md) $\eta^* = 1/\xi^*$:

- strictly increases with $\varphi$;
- strictly decreases with $\tau$, $\beta$, $\delta$ and $\bar\delta$.

As $\sigma \to 0$ with the other parameters fixed, $\xi^* \to \bar\delta/\mu$, that is $\eta^* \to \mu/\bar\delta$, where $\mu = \varphi e^* = \varphi (1 - \tau) - \beta (\rho + \delta + \bar\delta)$, which is positive because $e^* > 0$; this is the limit of footnote 11.

## Depends on

- [Entrepreneurs with geometric Brownian productivity](entrepreneurs-with-geometric-brownian-productivity.md)
- [Power-law inequality](../../../not-yet-classified/jones-kim-entrepreneurs/is-power-law-inequality.md)
- [Optimal entrepreneurial effort](optimal-entrepreneurial-effort.md)
- [The stationary income distribution is Pareto](the-stationary-income-distribution-is-pareto.md)

## Proof depends on

- [The stationary income distribution is Pareto](the-stationary-income-distribution-is-pareto.md): the formula for $\xi^*$.

With $\mu = \varphi e^*$, $\tilde\mu = \varphi e^* - \sigma^2/2$ equals the expression above. As a function of $(\tilde\mu, \bar\delta)$,

$$\frac{\partial \xi^*}{\partial \tilde\mu} = \frac{1}{\sigma^2}\Bigl(\frac{\tilde\mu}{\sqrt{\tilde\mu^2 + 2 \sigma^2 \bar\delta}} - 1\Bigr) < 0, \qquad \frac{\partial \xi^*}{\partial \bar\delta} = \frac{1}{\sqrt{\tilde\mu^2 + 2 \sigma^2 \bar\delta}} > 0.$$

The parameter $\tilde\mu$ increases with $\varphi$, because $1 - \tau > 0$, and decreases with $\tau$, $\beta$, $\delta$ and $\bar\delta$. A larger $\bar\delta$ also raises $\xi^*$ directly. Since $\eta^* = 1/\xi^*$, the signs follow. For the limit,

$$\xi^* = \frac{2 \bar\delta}{\tilde\mu + \sqrt{\tilde\mu^2 + 2\sigma^2 \bar\delta}},$$

and as $\sigma \to 0$ the denominator tends to $2\mu$, because $\tilde\mu = \mu - \sigma^2/2 \to \mu$ and $\mu > 0$, so $\xi^* \to \bar\delta/\mu$.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.B, the comparative statics after Proposition 2 (p. 1801), and footnote 11 for the limit as $\sigma^2 \to 0$, which it writes $\eta^* \to \mu^*/\bar\delta$; this page reads its $\mu^*$ as $\varphi e^*$, the $\mu$ above. The effect of $\sigma^2$ itself, discussed in the footnote, is not stated here.
