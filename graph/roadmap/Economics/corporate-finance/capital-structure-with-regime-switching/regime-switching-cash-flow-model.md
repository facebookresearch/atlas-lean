# Firm cash flows driven by an idiosyncratic diffusion and a two-state aggregate shock

On a complete probability space $(\Omega, \mathcal F, P)$, used for valuation with riskless rate $r$, an infinitely lived firm earns operating profit $f(x_t, y_t) = x_t y_t$. The idiosyncratic shock follows the geometric Brownian motion $dx_t = \mu x_t\,dt + \sigma x_t\,dW_t$ with $x_0 > 0$, constants $\mu < r$ and $\sigma > 0$, and $W$ a standard Brownian motion. The aggregate shock $(y_t)$ is independent of $(x_t)$ and is a two-state Markov chain with values $y_H > y_L > 0$, leaving state $i \in \{L, H\}$ at rate $\lambda_i > 0$, so that the time $\ell_i$ to leave state $i$ satisfies $P(\ell_i > t) = e^{-\lambda_i t}$. Both shocks are observed by all agents, and operating profit is taxed at rate $\tau$ with full loss offsets.

The firm has debt with constant principal $p$ and total coupon $c$, and continuously retires principal at rate $m p$, replacing it with identical new debt, so that average maturity is $1/m$: debt from one issue is retired at rate $m$, so the fraction still outstanding at time $t$ is $e^{-mt}$, the retirement time has density $m e^{-mt}$, and its mean is $\int_0^\infty t\,m e^{-mt}\,dt = 1/m$. Shareholders choose the default policy; in default the firm is liquidated for $\alpha_i A_i(x)$ in regime $i$, where $\alpha_i \in (0, 1)$ is a regime-dependent recovery rate and

$$
A_i(x) = \mathbb{E}^P\Bigl[\int_0^\infty e^{-rt}(1 - \tau)\,x_t y_t\,dt \Bigm| x_0 = x,\ y_0 = y_i\Bigr]
$$

is the abandonment value, the value of a perpetual claim to the after-tax operating profit.

## Depends on

- [Existence of Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- D. Hackbarth, J. Miao and E. Morellec, "Capital structure, credit risk, and macroeconomic conditions", *Journal of Financial Economics* 82(3):519–550, 2006, [doi:10.1016/j.jfineco.2005.10.003](https://doi.org/10.1016/j.jfineco.2005.10.003), Section 2.1 (equations (1)–(2) and the debt structure) and Section 3 (equations (3)–(4)).
