# Diamond–Dybvig bank runs and demand-deposit contracts

Work in the [Diamond–Dybvig economy](diamond-dybvig-banking-economy.md) with technology return $R > 1$, type 1 probability $t$, discount factor $\rho\in(R^{-1},1]$, and a utility function $u$ with relative risk aversion greater than one.

**Theorem (Diamond and Dybvig, 1983).**

1. *Optimal risk sharing.* The ex ante optimal allocation under full information gives type 1 agents consumption $c_1^{1*}$ at $T=1$ only and type 2 agents consumption $c_2^{2*}$ at $T=2$ only, where these amounts are characterized by

    $$
    u'(c_1^{1*})=\rho R\,u'(c_2^{2*}),\qquad t\,c_1^{1*}+\frac{(1-t)\,c_2^{2*}}{R}=1,
    $$

    and satisfy $1 < c_1^{1*} < c_2^{2*} < R$. This allocation is incentive compatible, and it strictly improves on the allocation without trade, in which each agent consumes $1$ if of type 1 and $R$ if of type 2.

2. *Good equilibrium and bank run.* Under the demand-deposit contract with $r_1=c_1^{1*}$, there is a Nash equilibrium in which type 1 depositors withdraw at $T=1$ and type 2 depositors wait; it attains the optimal allocation. There is also a bank-run equilibrium in which every depositor withdraws at $T=1$, because $r_1 > 1$ exceeds the per-unit liquidation value of the bank's assets; its ex ante expected utility is lower than that of the allocation without trade.

3. *Suspension of convertibility.* If $t$ is known, the demand-deposit contract with $r_1=c_1^{1*}$ and suspension of convertibility at $\hat{f}=t$ makes waiting a dominant strategy for type 2 depositors, so the optimal allocation is the unique Nash equilibrium.

4. *Random withdrawals and deposit insurance.* Suppose the fraction $t$ of type 1 agents is random with a nondegenerate distribution on $(0,1)$, so that the optimal allocation $(c^{1*}(t),c^{2*}(t))$ is state contingent. Then no demand-deposit contract of the bank that satisfies the sequential service constraint attains optimal risk sharing; in particular, suspension of convertibility at a fixed level $\hat{f}$ cannot. Government deposit insurance, financed by a tax $\tau(f)$ on date-1 withdrawals that is set after the realized fraction $f$ of withdrawals is known, by a government that is not bound by sequential service, makes withdrawal according to type a dominant strategy and attains the optimal allocation as the unique Nash equilibrium.

## Depends on

- [Diamond–Dybvig banking economy](diamond-dybvig-banking-economy.md)

## Expansion

The theorem is to be broken into the following child statements, one for each claim of parts 1 to 4.

- Optimal allocation: the planner's problem of maximizing $t\,u(c_1^1)+(1-t)\rho\,u(c_1^2+c_2^2)$ subject to the resource constraint gives type 2 agents nothing at $T=1$ and type 1 agents nothing at $T=2$, the stated first-order condition, and, by relative risk aversion greater than one, $1\lt c_1^{1*}\lt c_2^{2*}\lt R$, with incentive compatibility and the improvement on autarky.
- Good equilibrium: with $r_1=c_1^{1*}$, withdrawing by type is a Nash equilibrium, checked with $V_1$ and $V_2$ at $f=t$, and it attains the optimal allocation.
- Run equilibrium: everyone withdrawing at $T=1$ is a Nash equilibrium because $r_1>1$, checked with $V_1$ and $V_2$ at $f=1$, and its ex ante expected utility is below autarky.
- Suspension of convertibility: with $t$ known and suspension at $\hat{f}=t$, the date-2 payoff of a waiting depositor is at least $r_1$ whatever the others do, so waiting is dominant for type 2 depositors and the optimal allocation is the unique equilibrium.
- Impossibility under sequential service: when $t$ is random with a nondegenerate distribution, the payment to a depositor withdrawing at $T=1$ can depend only on her place in line, not on the realized $t$, while $c^{1*}(t)$ varies with $t$; so no demand-deposit contract attains optimal risk sharing.
- Deposit insurance: a tax $\tau(f)$ set after the realized withdrawals $f$ restores the optimal payments in every state and makes withdrawal by type dominant.

## Sources

- Douglas W. Diamond and Philip H. Dybvig, "Bank runs, deposit insurance, and liquidity", *Journal of Political Economy* 91(3):401–419, 1983, [doi:10.1086/261155](https://doi.org/10.1086/261155).
