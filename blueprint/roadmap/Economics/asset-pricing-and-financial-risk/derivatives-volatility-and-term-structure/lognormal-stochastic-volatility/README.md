# Lognormal stochastic volatility model

In the lognormal stochastic volatility model, driven by a standard two-dimensional Brownian motion $(W, B)$, the forward price and its
volatility follow $dF_t = \sigma_tF_t\,dW_t$ and $d\sigma_t = \alpha\sigma_t\,dZ_t$ with $Z = \rho W + \sqrt{1 - \rho^2}\,B$, where $\alpha > 0$,
$\rho \in [-1, 1]$ and the initial values $F_0$ and $\sigma_0$ are positive: the volatility is a geometric Brownian motion
correlated with the price, made precise by explicit stochastic exponentials. For every correlation the forward price is a
positive integrable supermartingale.

## Idea

The volatility grows geometrically, so the coefficients $(\sigma, F) \mapsto (\alpha\sigma, \sigma F)$ are not of linear growth.
Stopping at the times the volatility exceeds a level makes the stopped forward price a stochastic exponential with a bounded
integrand, hence a martingale; so $F$ is a nonnegative local martingale, and Fatou's lemma gives the supermartingale property.
Lions and Musiela also study when $F$ is a true martingale (see Sources).

## Statements

- [Lognormal stochastic volatility model](lognormal-sv-model.md)
- [The lognormal stochastic volatility forward price is a supermartingale](lognormal-sv-supermartingale.md)

## Sources

- P.-L. Lions and M. Musiela, "Correlations and bounds for stochastic volatility models", *Annales de l'Institut Henri Poincaré C, Analyse non linéaire* 24(1):1–16, 2007, <https://doi.org/10.1016/j.anihpc.2005.05.007>, Sections 1–2.1.
