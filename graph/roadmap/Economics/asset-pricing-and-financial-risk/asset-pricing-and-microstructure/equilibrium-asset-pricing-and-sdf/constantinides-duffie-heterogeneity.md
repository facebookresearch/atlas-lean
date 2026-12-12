# Constantinides-Duffie idiosyncratic-income asset pricing

Any arbitrage-free price process satisfying a mild bound can be supported as a no-trade equilibrium of an economy of CRRA consumers who face suitably chosen persistent, uninsurable idiosyncratic income shocks whose dispersion rises in bad times.

**Setting.** Discrete dates $t=0,1,\dots$ and a filtration $(\mathcal{F}_t)$. Aggregate consumption $C_t>0$ and dividend and price processes of traded assets are given and admit a strictly positive [stochastic discount factor](stochastic-discount-factor.md) $m_{t+1}$, so that every gross return satisfies $E_t[m_{t+1}R_{t+1}]=1$ (equivalently, an [equivalent martingale measure](../arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md) exists). Fix $\gamma>0$ and $\beta\in(0,1)$ with

$$
y_{t+1}^2=\frac{2}{\gamma(\gamma+1)}\Big(\log m_{t+1}-\log\beta+\gamma\log\frac{C_{t+1}}{C_t}\Big)\ge0\qquad\text{for all }t,
$$

with $y_{t+1}\ge0$ being $\mathcal{F}_{t+1}$-measurable. Consumers $i$ receive income with consumption shares $\delta_{i,t}$ evolving as $\delta_{i,t+1}=\delta_{i,t}\exp(\eta_{i,t+1}y_{t+1}-y_{t+1}^2/2)$, where the $\eta_{i,t+1}$ are standard normal, independent across consumers and of $\mathcal{F}_{t+1}$.

**Theorem (Constantinides and Duffie 1996).** If each consumer has utility $E[\sum_t\beta^tc^{1-\gamma}/(1-\gamma)]$ (logarithmic when $\gamma=1$) and consumes the endowment $c_{i,t}=\delta_{i,t}C_t$, assume the source's admissibility/no-Ponzi, transversality and utility-integrability conditions and its aggregation construction with $\int c_{i,t}\,di=C_t$ in every date. The Euler equations below, together with the budget and transversality conditions and concavity, establish optimality at no trade; the aggregation condition gives market clearing. For every gross return,

$$
E_t\Big[\beta\Big(\frac{c_{i,t+1}}{c_{i,t}}\Big)^{-\gamma}R_{t+1}\Big]=E_t[m_{t+1}R_{t+1}]=1.
$$

## Expansion

- Average the shock over $\eta$: $E[\exp(-\gamma\eta y+\gamma y^2/2)]=\exp(\gamma(\gamma+1)y^2/2)$, so the individual marginal rate of substitution integrates to $m_{t+1}$ by the choice of $y_{t+1}$.
- The Euler equations at zero trade hold for each consumer and each asset; concavity makes them sufficient for optimality under the stated integrability.
- Market clearing holds in aggregate by a law of large numbers across consumers since $E[\exp(\eta y-y^2/2)]=1$.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)
- [Equivalent (local/sigma-) martingale measure](../arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md)

## Proof depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Constantinides and Duffie, Asset pricing with heterogeneous consumers (1996)](https://doi.org/10.1086/262023)
