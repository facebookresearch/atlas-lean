# Gyongy mimicking theorem

An Itô process with bounded, uniformly elliptic coefficients has the same one-dimensional marginal laws as a weak solution of a stochastic differential equation whose drift and covariance coefficients are the conditional expectations of the original drift and covariance given the current state.

**Setting.** On a filtered probability space let $W$ be a $d$-dimensional Brownian motion and

$$
X_t=x_0+\int_0^t\beta_u\,\mathrm{d}u+\int_0^t\delta_u\,\mathrm{d}W_u,\qquad t\ge0,
$$

with $x_0\in\mathbb{R}^d$, progressively measurable bounded $\beta$ and $\delta$, and $\delta_u\delta_u^\top\ge\lambda I$ for some $\lambda>0$.

**Theorem (Gyöngy 1986).** There are measurable functions $b:[0,\infty)\times\mathbb{R}^d\to\mathbb{R}^d$ and $\sigma:[0,\infty)\times\mathbb{R}^d\to\mathbb{R}^{d\times d}$ with

$$
b(t,X_t)=\mathbb{E}[\beta_t\mid X_t],\qquad \sigma\sigma^\top(t,X_t)=\mathbb{E}[\delta_t\delta_t^\top\mid X_t]
$$

for almost every $t$, and a weak solution $Y$ of $\mathrm{d}Y_t=b(t,Y_t)\,\mathrm{d}t+\sigma(t,Y_t)\,\mathrm{d}\widetilde W_t$, $Y_0=x_0$, such that $Y_t$ and $X_t$ have the same law for every $t\ge0$.

**Financial reading.** For a stochastic volatility price $\mathrm{d}S_t=rS_t\,\mathrm{d}t+v_tS_t\,\mathrm{d}W_t$ satisfying the hypotheses for $\ln S$, the local volatility $\sigma_{\mathrm{loc}}(t,K)^2=\mathbb{E}[v_t^2\mid S_t=K]$ reproduces all European call prices.

## Expansion

- Use Krylov's estimates to show that $X_t$ has a density for almost every $t$, so the conditional expectations define measurable coefficients.
- Show that both marginal flows solve the same weak forward Kolmogorov equation.
- Construct $Y$ by smoothing the coefficients, solving, and passing to a weak limit using uniform ellipticity and boundedness.
- Obtain the marginals of $Y$ from the mimicking construction, which preserves the one-dimensional laws of $X$. Uniqueness for the forward equation is not available for arbitrary bounded measurable coefficients.

## Depends on

- [Local volatility diffusion](local-volatility-diffusion.md)

## Proof depends on

None.

## Sources

- [I. Gyöngy, Mimicking the one-dimensional marginal distributions of processes having an Itô differential, Probability Theory and Related Fields 71 (1986), 501-516](https://doi.org/10.1007/bf00699039)
