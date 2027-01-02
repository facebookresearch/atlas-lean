# Kiyotaki-Moore credit-cycle amplification

In the collateral-constrained economy, a one-period productivity shock has amplified and persistent effects on borrowers' land holdings and land prices, because land prices and borrowers' net worth reinforce each other through a static and an intertemporal multiplier.

**Setting.** Take the [Collateral-constrained credit economy](collateral-constrained-credit-economy.md) at its steady state with binding collateral constraint, where $u^*=a$, $G'(\bar K-k^*)=aR$ and $q^*=aR/(R-1)$. Let $u(k)=G'(\bar K-k)/R$ be the user cost that clears the land market and define $\eta>0$ by

$$
\frac{1}{\eta}=\frac{d\ln u(k)}{d\ln k}\Big|_{k=k^*}.
$$

At date $t$ the output of farmers and gatherers is unexpectedly multiplied by $1+\Delta$ for one period, with $\Delta$ small. Consider the local perfect-foresight equilibrium with binding collateral and zero farmer consumption of tradable output at every post-shock date, and impose $\lim_{s\to\infty}R^{-s}q_{t+s}=0$ (Kiyotaki–Moore Assumption 3). Hats denote proportional deviations from the steady state.

**Theorem (Kiyotaki and Moore 1997).** To first order in $\Delta$,

$$
\hat k_t=\frac{1}{1+1/\eta}\left(1+\frac{R}{R-1}\,\frac{1}{\eta}\right)\Delta,\qquad \hat q_t=\frac{1}{\eta}\,\Delta,\qquad \hat k_{t+s}=\frac{\eta}{1+\eta}\,\hat k_{t+s-1}\ \ (s\ge1).
$$

The term $1$ is the static effect of higher current net worth; the term $\frac{R}{R-1}\frac{1}{\eta}$ is the intertemporal multiplier from capital gains on land as future land prices rise. Together the factor of $\Delta$ in $\hat k_t$ is $1+\frac{1}{(R-1)(\eta+1)}$, which is large for $R$ near one. So for $\Delta\ne0$ the land-holding response has the sign of $\Delta$ and, to first order, exceeds it in absolute value; it decays geometrically.

## Expansion

- Linearize the binding-constraint law $u_tk_t=(a+q_t)k_{t-1}-Rb_{t-1}$ with $Rb_{t-1}$ fixed at the shock date and the gatherers' pricing equation.
- Solve the forward-looking land price as the discounted sum of future user costs to obtain $\hat q_t$ in terms of the path of $\hat k$.
- Use the predetermined-debt structure after date $t$ to get the geometric persistence factor $\eta/(1+\eta)$, then substitute back for $\hat k_t$.

## Depends on

- [Collateral-constrained credit economy](collateral-constrained-credit-economy.md)

## Proof depends on

- [Collateral-constrained credit economy](collateral-constrained-credit-economy.md)

## Sources

- [Kiyotaki and Moore (1997), Credit Cycles, Journal of Political Economy 105(2), 211-248](https://doi.org/10.1086/262072)
