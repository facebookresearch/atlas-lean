# Holmstrom-Tirole private and public supply of liquidity

Firms facing interim reinvestment needs must secure liquidity in advance because only part of continuation value is pledgeable; pooling suffices for idiosyncratic shocks, but aggregate shocks call for publicly supplied liquidity.

**Setting.** A firm with net worth $A>0$ invests $I$ at date $0$. At date $1$ a per-unit liquidity need $\rho\ge 0$ is drawn from a continuous distribution function $G$ with $G(\rho)>0$ for $\rho>0$ and a strictly positive continuous density near the optimal cutoff; the firm continues iff it covers $\rho I$, which it does iff $\rho\le\hat{\rho}$. Per-unit continuation value is $\rho_1$ and per-unit pledgeable income is $\rho_0<\rho_1$. Let $c(\hat\rho)=\big(1+\int_0^{\hat\rho}\rho\,dG(\rho)\big)/G(\hat\rho)$ be the expected unit cost of continuing projects.

**Theorem (Holmström and Tirole 1998).**

1. If $\rho_0<c(\hat\rho)<\rho_1$ near the optimum, the entrepreneur's utility is $\frac{\rho_1-c(\hat\rho)}{c(\hat\rho)-\rho_0}A$, and the optimal cutoff $\rho^*\in(\rho_0,\rho_1)$ is the unique solution of

    $$
    \int_0^{\rho^*}G(\rho)\,d\rho=1.
    $$

2. In any continuation state with $\rho>\rho_0$, new claims on that firm's continuation output can cover at most $\rho_0 I$, so liquidity of $(\rho-\rho_0)I$ must come from elsewhere.
3. In the source's idiosyncratic-shock economy, an intermediary can pool the shortfalls and implement the second best.
4. In the source's aggregate liquidity-shortage case, the second-best continuation plan requires more liquidity in some aggregate states than corporate claims can supply; state the source's conditions for welfare gains from claims backed by consumer taxation.

## Expansion

- Write break-even and incentive constraints to express the borrowing capacity and utility in terms of $c(\hat\rho)$.
- Minimize $c$; integrating by parts turns $c'(\hat\rho)=0$ into $\int_0^{\hat\rho}G=1$, equivalently $\hat\rho=c(\hat\rho)$. The positive density makes this cutoff the only minimizer; without it the root of the integral equation is a minimizer, not necessarily the only one.
- Use the law of large numbers for idiosyncratic shocks, and show that under aggregate shocks the corporate sector's own claims cannot cover the bad state, so outside claims add value.

## Depends on

- [Pledgeable income under moral hazard](pledgeable-income.md)

## Proof depends on

- [Holmstrom-Tirole credit rationing and the equity multiplier](holmstrom-tirole-equity-multiplier.md)

## Sources

- [B. Holmström, J. Tirole, Private and Public Supply of Liquidity, Journal of Political Economy 106 (1998) 1–40](https://doi.org/10.1086/250001)
