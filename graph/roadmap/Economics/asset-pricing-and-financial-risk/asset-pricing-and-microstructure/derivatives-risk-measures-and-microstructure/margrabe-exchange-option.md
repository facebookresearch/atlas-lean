# Margrabe exchange option formula

The option to exchange one lognormal asset for another has a closed-form price that depends only on the two current prices, the relative volatility and the maturity; the interest rate drops out because the second asset can serve as numeraire.

**Setting.** Under a pricing measure $\mathbb{Q}$ with constant rate $r$, two non-dividend-paying assets follow

$$
\mathrm{d}S^i_t=rS^i_t\,\mathrm{d}t+s_iS^i_t\,\mathrm{d}W^i_t,\qquad i=1,2,
$$

with $s_1,s_2>0$, $\mathrm{d}\langle W^1,W^2\rangle_t=\rho\,\mathrm{d}t$, $\rho\in[-1,1]$, and $S^i_0>0$. Put $\sigma^2=s_1^2+s_2^2-2\rho s_1s_2$ and assume $\sigma>0$. The claim pays $(S^1_T-S^2_T)^+$ at $T>0$.

**Theorem (Margrabe 1978).** The time-$0$ price of the exchange option is

$$
V_0=S^1_0\,\Phi(d_1)-S^2_0\,\Phi(d_2),\qquad d_1=\frac{\ln(S^1_0/S^2_0)+\tfrac12\sigma^2T}{\sigma\sqrt{T}},\quad d_2=d_1-\sigma\sqrt{T},
$$

where $\Phi$ is the standard normal distribution function. The price does not depend on $r$. If $\sigma=0$ the ratio $S^1/S^2$ is deterministic and $V_0=(S^1_0-S^2_0)^+$.

**Proof idea.** Under the measure with numeraire $S^2$, the ratio $S^1/S^2$ is a driftless geometric Brownian motion with volatility $\sigma$, and $V_0=S^2_0\,\mathbb{E}[(S^1_T/S^2_T-1)^+]$ is a Black-Scholes call with zero rate and unit strike.

## Depends on

- [Equivalent martingale measure](../arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md)

## Proof depends on

- [Change of numeraire and the forward measure](../../../interest-theory-and-fixed-income/term-structure-and-fixed-income-theorems/affine-and-libor-term-structure-models/change-of-numeraire-forward-measure.md)

## Sources

- [W. Margrabe, The value of an option to exchange one asset for another, Journal of Finance 33 (1978), 177-186](https://doi.org/10.1111/j.1540-6261.1978.tb03397.x)
