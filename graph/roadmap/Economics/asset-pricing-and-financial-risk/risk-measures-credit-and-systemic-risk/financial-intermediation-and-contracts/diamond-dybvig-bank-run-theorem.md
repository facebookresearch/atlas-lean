# Diamond–Dybvig Bank Runs and Demand-Deposit Contracts

Work in the Diamond–Dybvig economy with technology return $R > 1$, type 1 probability $t$, discount factor $\rho\in(R^{-1},1]$, and a utility function $u$ with relative risk aversion greater than one.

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

- [Costly State Verification and Banking Models](costly-state-verification-and-banking-models.md)

## Proof depends on

- [Costly State Verification and Banking Models](costly-state-verification-and-banking-models.md)

## Expansion

A proof must establish the four parts in turn. For the first, a proof must solve the planner's problem of maximizing $t\,u(c_1^1)+(1-t)\rho\,u(c_1^2+c_2^2)$ subject to the resource constraint, show that type 2 agents receive nothing at $T=1$ and type 1 agents nothing at $T=2$, derive the first-order condition, and use relative risk aversion greater than one to obtain $c_1^{1*} > 1$ and $c_2^{2*} < R$. For the second, it must compute the payoffs $V_1$ and $V_2$ at $f=t$ and at $f=1$ and check the equilibrium conditions, using $r_1 > 1$ for the run. For the third, it must show that with suspension at $\hat{f}=t$ the date-2 payoff of a waiting depositor is at least $r_1$ whatever the others do. For the fourth, it must prove the impossibility result, using that under sequential service the payment to a depositor withdrawing at $T=1$ can depend only on her place in line and not on the realized total $t$, whereas the optimal $c^{1*}(t)$ varies with $t$; and it must show that a tax $\tau(f)$, set after the realized withdrawals $f$ are known, restores the optimal payments in every state.

## Sources

- Douglas W. Diamond and Philip H. Dybvig, "Bank Runs, Deposit Insurance, and Liquidity", *Journal of Political Economy* 91(3):401–419, 1983, [doi:10.1086/261155](https://doi.org/10.1086/261155).
