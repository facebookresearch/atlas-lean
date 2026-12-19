# Collateral-constrained credit economy

A collateral-constrained credit economy is one in which borrowers cannot commit to repay, so debt is limited by the next-period market value of a durable asset, land, that borrowers also use in production; land's price and borrowers' net worth then interact.

**Setting.** Time is discrete, $t=0,1,\dots$, with perfect foresight. Land is in fixed supply $\bar K>0$. Farmers (borrowers) produce $a k_{t-1}$ tradable output at date $t$ from land $k_{t-1}$, with $a>0$. Gatherers (lenders) produce $G(\bar K-k_{t-1})$ at date $t$ from the remaining land, with $G$ strictly increasing and strictly concave, and are deep-pocketed and risk neutral, so the gross interest rate is a constant $R>1$. Land trades at price $q_t>0$.

**Definition (Collateral-constrained equilibrium).** Farmers choose land $k_t\ge0$, debt $b_t$ and consumption $x_t\ge0$ subject to the flow budget and the collateral constraint

$$
q_t\left(k_t-k_{t-1}\right)+R\,b_{t-1}+x_t=a\,k_{t-1}+b_t,\qquad R\,b_t\le q_{t+1}k_t .
$$

Gatherers are indifferent between land and loans, so

$$
q_t=\frac{1}{R}\Big(q_{t+1}+G'\big(\bar K-k_t\big)\Big).
$$

For the Kiyotaki–Moore basic model let farmers maximize $\sum_{t\ge0}\beta_f^t(x_t+c k_{t-1})$, with $0<\beta_f<1/R$ and nontradable output $c k_{t-1}$ satisfying $c>(\beta_f^{-1}-1)a$. Given initial land and debt, an equilibrium satisfies this optimality condition, the budget and collateral constraints, and land-market clearing with $\bar K-k_t$ held by gatherers. The gatherers' pricing equality applies when their land holding is interior. When the collateral constraint binds, farmers' net worth is $(a+q_t)k_{t-1}-Rb_{t-1}$ and the user cost of land is $u_t=q_t-q_{t+1}/R$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kiyotaki and Moore (1997), Credit Cycles, Journal of Political Economy 105(2), 211-248](https://doi.org/10.1086/262072)
