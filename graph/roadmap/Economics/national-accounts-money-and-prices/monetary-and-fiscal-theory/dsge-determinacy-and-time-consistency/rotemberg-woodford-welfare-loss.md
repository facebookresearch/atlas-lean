# Rotemberg-Woodford quadratic welfare approximation

In the Calvo sticky-price economy with an efficient zero-inflation steady state, expected household utility is, to second order, a negative multiple of the discounted sum of squared inflation plus a weighted squared welfare-relevant output gap.

**Setting.** Household utility $u(C)-v(N)$ with inverse intertemporal elasticity $\sigma>0$ and inverse Frisch elasticity $\eta\ge0$ at the steady state; a continuum of goods with elasticity of substitution $\theta>1$; linear technology $Y_i=AN_i$; Calvo non-adjustment probability $\alpha\in(0,1)$; discount factor $\beta\in(0,1)$; a constant employment subsidy makes the zero-inflation steady state efficient. Let

$$
\varphi=\frac{(1-\alpha)(1-\alpha\beta)}{\alpha},\qquad \kappa=\varphi(\sigma+\eta),
$$

let $\pi_t$ be inflation and $x_t$ the log gap between output and its efficient level, and let shocks be bounded with size parameter $\xi$. Assume that $u$ and $v$ are of class $C^3$ near the steady state, and consider policies under which $\pi_t$ and $x_t$ are at most of order $\xi$, uniformly in time and state. The relative log prices inherited at date $0$ are fixed and at most of order $\xi$, uniformly over the goods. So the inherited dispersion $\Delta_{-1}=\int_0^1(p_{i,-1}/P_{-1})^{-\theta}\,di$, where $P$ is the price index, satisfies $\Delta_{-1}-1=O(\xi^2)$.

**Theorem (Rotemberg and Woodford 1997).**

$$
\mathbb{E}_0\sum_{t\ge0}\beta^t\frac{U_t-\bar U}{\bar U_C\bar Y}=-\frac{\theta}{2\varphi}\,\mathbb{E}_0\sum_{t\ge0}\beta^t\left(\pi_t^2+\frac{\kappa}{\theta}x_t^2\right)+\text{t.i.p.}+O(\|\xi\|^3),
$$

for these policies, where t.i.p. collects terms independent of policy, and $\kappa$ is the slope of the [New Keynesian Phillips curve](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/calvo-staggered-pricing-and-nkpc.md).

**Remark.** The elasticities at the steady state alone do not give a remainder of third order. Adding $|N-\bar N|^{5/2}$ to $v(N)$ changes neither the steady state nor $\sigma$ and $\eta$, but it adds a term of order $\|\xi\|^{5/2}$.

## Expansion

- Expand utility to second order around the efficient steady state; the subsidy removes linear terms in output.
- Aggregate disutility of labor depends on price dispersion; show $\sum_t\beta^t\operatorname{var}_i\log p_{it}$ equals $\frac{\alpha}{(1-\alpha)(1-\alpha\beta)}\sum_t\beta^t\pi_t^2$ up to t.i.p. and third-order terms.
- Combine the dispersion term, weighted by $\theta/2$, with the curvature term $\frac{\sigma+\eta}{2}x_t^2$.

## Depends on

- [Calvo staggered pricing and the New Keynesian Phillips curve](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/calvo-staggered-pricing-and-nkpc.md)

## Proof depends on

None.

## Sources

- Julio J. Rotemberg and Michael Woodford, An optimization-based econometric framework for the evaluation of monetary policy, NBER Macroeconomics Annual 12, 297-346, 1997: [doi:10.1086/654340](https://doi.org/10.1086/654340)
