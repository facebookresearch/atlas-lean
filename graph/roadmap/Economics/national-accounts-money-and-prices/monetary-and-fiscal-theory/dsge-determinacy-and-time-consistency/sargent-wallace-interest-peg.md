# Sargent-Wallace price-level indeterminacy under a peg

In a linear rational expectations model with surprise supply, deterministic money-supply feedback rules leave the distribution of output unchanged, and an interest-rate rule fixes only expected inflation, so the price level is indeterminate, while a money-supply rule that admits a bounded equilibrium pins it down.

**Setting.** Log output $y_t$, price $p_t$, money $m_t$, nominal rate $r_t$ satisfy, for $t\ge1$,

$$
y_t=y^n+a(p_t-\mathbb{E}_{t-1}p_t)+u_t,\quad y_t=b_0-b_1\left(r_t-\mathbb{E}_{t-1}p_{t+1}+\mathbb{E}_{t-1}p_t\right)+v_t,\quad m_t=p_t+c_1y_t-c_2r_t+w_t,
$$

with $a,b_1,c_1,c_2>0$ and $(u_t,v_t,w_t)$ i.i.d. with mean zero and finite variances. A *money rule* specifies a process $m_t$ predictable from exogenous history, independent of endogenous equilibrium prices. For the price-shift claim an *interest rule* specifies $r_t$ predictably from exogenous history or from variables unchanged by a common additive shift of all nominal log levels. Equilibria are linear with bounded second moments.

**Theorem (Sargent and Wallace 1975).**

1. Under any money rule, $y_t-y^n$ equals the same linear function of $(u_t,v_t,w_t)$ for every choice of rule coefficients; hence the distribution of output does not depend on the rule.
2. Under any interest rule, if $(y_t,p_t,m_t)$ is an equilibrium then so is $(y_t,p_t+\delta,m_t+\delta)$ for every $\delta\in\mathbb{R}$; the price level is indeterminate.
3. Under a money rule that admits an equilibrium with bounded second moments, its price process is unique.

## Expansion

- Subtract time-$(t-1)$ expectations from each equation: the deterministic rule terms cancel, so surprises $p_t-\mathbb{E}_{t-1}p_t$ solve a $3\times3$ linear system in current shocks independent of the rule.
- Under an interest rule all equations involve $p$ only through differences $p_t-\mathbb{E}_{t-1}p_t$ and expected inflation, except money demand, which then just determines $m_t$; adding a constant to $p$ and $m$ preserves every equation.
- Under a money rule, money demand gives a forward difference equation in $\mathbb{E}_{t-1}p_t$ with root $c_2/(1+c_2)<1$, whose unique bounded solution is the forward sum.

## Depends on

None.

## Proof depends on

None.

## Sources

- Thomas J. Sargent and Neil Wallace, Rational expectations, the optimal monetary instrument, and the optimal money supply rule, Journal of Political Economy 83(2), 241-254, 1975: [doi:10.1086/260321](https://doi.org/10.1086/260321)
