# Holmstrom-Tirole credit rationing and the equity multiplier

Under moral hazard with private benefits, a firm can lever its net worth only by the inverse of one minus per-unit pledgeable income, and costly monitoring by an intermediary extends credit to firms with intermediate capital.

**Setting (variable investment).** Investment scale $I\ge 0$, net worth $A>0$, per-unit success return $R$, success probabilities $p_H>p_L\ge 0$ with $\Delta p=p_H-p_L$, private benefit $BI$ from shirking, zero interest. Per-unit pledgeable income is $\rho_0=p_H(R-B/\Delta p)$ and per-unit value $\rho_1=p_HR$, with $0\le\rho_0<1<\rho_1$ (so the full success payoff can cover the incentive-compatible entrepreneurial stake).

**Setting (monitoring, fixed investment).** A project of size $I$; uninformed capital requires gross return $r>0$, informed capital $\beta>r$. Monitoring at private cost $c>0$ reduces the private benefit from $B$ to $b<B$, and $B-b>c\,(1-r/\beta)$. The success return satisfies $R\ge(b+c)/\Delta p$, so that it covers the stakes of the entrepreneur and of the monitor.

**Theorem (Holmström and Tirole 1997).**

1. The maximal investment is $I=kA$ with equity multiplier $k=1/(1-\rho_0)$, and the entrepreneur's net utility is $(\rho_1-1)kA$.
2. Direct finance is feasible iff $A\ge\bar{A}$ and monitored finance is feasible iff $A\ge\underline{A}$, where

    $$
    \bar{A}=I-\frac{p_H}{r}\Big(R-\frac{B}{\Delta p}\Big),\qquad \underline{A}=I-\frac{p_Hc}{\beta\,\Delta p}-\frac{p_H}{r}\Big(R-\frac{b+c}{\Delta p}\Big),
    $$

    and $\underline{A}<\bar{A}$. Firms with $A\in[\underline{A},\bar{A})$ obtain credit only through a monitor.

## Depends on

- [Pledgeable income under moral hazard](pledgeable-income.md)

## Proof depends on

None.

## Sources

- [B. Holmström, J. Tirole, Financial Intermediation, Loanable Funds, and the Real Sector, Quarterly Journal of Economics 112 (1997) 663–691](https://doi.org/10.1162/003355397555316)
