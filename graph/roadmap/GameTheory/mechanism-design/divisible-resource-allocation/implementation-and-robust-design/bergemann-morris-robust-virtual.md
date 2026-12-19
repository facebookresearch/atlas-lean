# Robust virtual implementation

Bergemann and Morris characterized which social choice functions can be virtually implemented whatever the agents' beliefs and higher-order beliefs: exactly those that are ex post incentive compatible and robustly measurable, meaning they never separate types that no mechanism could tell apart.

**Setting.** There are $n\ge 2$ agents with finite payoff-type sets $\Theta_i$, $\Theta=\prod_i\Theta_i$, a finite outcome set $Y$ and von Neumann-Morgenstern utilities $u_i(y,\theta)$ extended to lotteries $\Delta(Y)$; no agent is indifferent over all of $Y$ at any $\theta$. A social choice function is $f:\Theta\to\Delta(Y)$. In a finite mechanism, let $R_i(\theta_i)$ be the set of messages of payoff type $\theta_i$ surviving iterated deletion of never-best responses against beliefs over $\Theta_{-i}$ and the others' surviving messages; $f$ is robustly virtually implementable if for every $\varepsilon>0$ some mechanism has nonempty $R_i(\theta_i)$ and satisfies $d(g(m),f(\theta))\le\varepsilon$ whenever $m_i\in R_i(\theta_i)$ for all $i$, as in [virtual implementation](virtual-implementation.md).

- **Ex post incentive compatibility.** $u_i(f(\theta),\theta)\ge u_i(f(\theta_i',\theta_{-i}),\theta)$ for all $i$, $\theta$ and $\theta_i'$.
- **Indistinguishability.** Set $\Psi^0_i(\theta_i)=\Theta_i$. Then $\theta_i'\in\Psi^{k+1}_i(\theta_i)$ iff $\theta_i'\in\Psi^k_i(\theta_i)$ and there is a belief $\psi\in\Delta(\Theta_{-i}\times\Theta_{-i})$, supported on pairs $(\theta_{-i},\theta'_{-i})$ with $\theta'_j\in\Psi^k_j(\theta_j)$ for all $j\ne i$, under which $\theta_i$ evaluating lotteries at $(\theta_i,\theta_{-i})$ and $\theta_i'$ evaluating them at $(\theta_i',\theta'_{-i})$ rank all lotteries identically. Let $\Psi_i=\bigcap_k\Psi_i^k$.
- **Robust measurability.** $f(\theta)=f(\theta')$ whenever $\theta_i'\in\Psi_i(\theta_i)$ for every $i$.

**Theorem (Bergemann and Morris 2009).** Assume no complete indifference: for every agent, own payoff type, and belief over the other payoff types, some two lotteries have different interim utilities. Robust virtual implementation implies ex post incentive compatibility and robust measurability. These conditions are also sufficient under the uniform economic property: there are lotteries $\bar y,z_1,\ldots,z_n$ such that, at every payoff profile $\theta$, $u_i(z_i,\theta)>u_i(\bar y,\theta)$ and $u_j(z_i,\theta)\le u_j(\bar y,\theta)$ for every $j\ne i$.

## Depends on

- [Virtual implementation](virtual-implementation.md)

## Proof depends on

None.

## Expansion

- Robust virtual implementation is equivalent to virtual implementation in rationalizable strategies of the mechanism, since rationalizable messages are exactly those played in some equilibrium of some type space.
- Necessity of ex post incentive compatibility: degenerate type spaces in which each agent is certain of the others' payoff types force truth to be an ex post best response; necessity of robust measurability: indistinguishable types can always choose the same rationalizable messages.
- Sufficiency: a mechanism mixing $f$ applied to reports with small-probability lottery tests that, round by round, make every report separable from the truth by the $\Psi$-process strictly worse, until only reports equivalent to the truth remain.

## Sources

- [Bergemann and Morris, Robust Virtual Implementation, reprinted in Robust Mechanism Design (World Scientific, 2012)](https://doi.org/10.1142/9789814374590_0008)
