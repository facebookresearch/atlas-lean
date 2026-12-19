# Bewley difficulty with the optimum quantity of money

With infinitely lived agents facing uninsurable idiosyncratic endowment risk and money as the only asset, no stationary monetary equilibrium exists when money pays a real return equal to the rate of time preference, so the Friedman rule cannot be implemented.

**Setting.** A continuum of agents with utility $\mathbb{E}\sum_t\beta^tu(c_t)$, $\beta\in(0,1)$, $u$ strictly increasing, strictly concave, $C^1$ and bounded; endowments $e_t$ i.i.d. across agents and time on a finite set with at least two points; money holdings $m_t\ge0$ (no borrowing). The government shrinks the money stock by lump-sum taxes $\tau\ge0$ so that the gross real return on money is $R$.

**Theorem (Bewley 1983).** If $\beta R=1$, there is no stationary monetary equilibrium, i.e. no stationary distribution of real balances with finite positive aggregate equal to the real money supply. For $\beta R<1$ with $R$ sufficiently close to $1/\beta$, stationary monetary equilibria exist.

## Expansion

- At $\beta R=1$, the Euler inequality makes marginal utility $u'(c_t)$ a nonnegative supermartingale, hence convergent almost surely.
- Nondegenerate endowment risk and the no-borrowing constraint imply that convergence forces $m_t\to\infty$ almost surely, so individual balances diverge.
- Divergence rules out an invariant distribution with finite mean, while the taxes financing the return require finite aggregate real balances.

## Depends on

- [Optimality of the Friedman rule](friedman-rule-optimality.md)

## Proof depends on

- [Precautionary saving and unbounded asset accumulation when beta(1+r) >= 1](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/heterogeneous-agent-incomplete-markets/precautionary-saving-and-asset-divergence-at-beta-r-one.md)

## Sources

- Truman Bewley, A difficulty with the optimum quantity of money, Econometrica 51(5), 1485-1504, 1983: [doi:10.2307/1912286](https://doi.org/10.2307/1912286)
