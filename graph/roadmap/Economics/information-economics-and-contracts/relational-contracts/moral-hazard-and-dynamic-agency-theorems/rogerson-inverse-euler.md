# Rogerson inverse Euler equation

In repeated moral hazard the optimal long-term contract equates the inverse marginal utility today with the discounted expected inverse marginal utility tomorrow, so the agent would like to save at the market rate whenever future pay is risky.

**Setting.** The repeated moral-hazard model of the linked definition, except that the principal borrows and lends at gross rate $R>0$ and the agent has no access to credit. Utility $u$ is differentiable on the interior of $C$, and consider an optimal contract whose payments $c_t(h^t,y_t)$ lie in the interior of $C$ along every history.

**Theorem (Rogerson 1985).** Writing $c_t=c_t(h^t,y_t)$ and $\mathbb{E}_t$ for expectation given $(h^t,y_t)$ under the recommended effort,

$$
\frac{1}{u'(c_t)}=\frac{1}{\beta R}\,\mathbb{E}_t\Big[\frac{1}{u'(c_{t+1})}\Big].
$$

Consequently $u'(c_t)\le\beta R\,\mathbb{E}_t[u'(c_{t+1})]$, strictly whenever $c_{t+1}$ is nondegenerate given $(h^t,y_t)$, so the agent would strictly gain from saving a small amount at rate $R$.

**Conventions.** Discounting is reconciled by the factor $\beta R$; with $\beta R=1$ the condition says $1/u'(c_t)$ is a martingale.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Sources

- [Rogerson (1985), Repeated Moral Hazard, Econometrica 53, 69–76](https://doi.org/10.2307/1911724)
