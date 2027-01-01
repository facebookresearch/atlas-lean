# Robust virtual implementation

Bergemann and Morris characterized which social choice functions can be virtually implemented whatever the agents' beliefs and higher-order beliefs: ex post incentive compatibility and robust measurability, meaning that types no mechanism could tell apart are never separated, are necessary, and they are sufficient under a uniform economic property.

**Setting.** There are $n\ge 2$ agents with finite payoff-type sets $\Theta_i$, $\Theta=\prod_i\Theta_i$, a finite outcome set $Y$ and von Neumann-Morgenstern utilities $u_i(y,\theta)$ extended to lotteries $\Delta(Y)$; no agent is indifferent over all of $Y$ at any $\theta$. A social choice function is $f:\Theta\to\Delta(Y)$. In a finite mechanism, let $R_i(\theta_i)$ be the set of messages of payoff type $\theta_i$ surviving iterated deletion of never-best responses against beliefs over $\Theta_{-i}$ and the others' surviving messages; $f$ is robustly virtually implementable if for every $\varepsilon>0$ some mechanism has nonempty $R_i(\theta_i)$ and satisfies $d(g(m),f(\theta))\le\varepsilon$ whenever $m_i\in R_i(\theta_i)$ for all $i$, as in [virtual implementation](virtual-implementation.md).

- **Ex post incentive compatibility.** $u_i(f(\theta),\theta)\ge u_i(f(\theta_i',\theta_{-i}),\theta)$ for all $i$, $\theta$ and $\theta_i'$.
- **Inseparable types.** Let $\succsim_{\theta_i,\lambda}$ be the ranking of lotteries by type $\theta_i$ under the belief $\lambda\in\Delta(\Theta_{-i})$. For nonempty sets $\Psi_j\subseteq\Theta_j$ say that $\Psi_{-i}=\prod_{j\ne i}\Psi_j$ separates $\Psi_i$ if the types $\theta_i\in\Psi_i$ cannot be given beliefs $\lambda_{\theta_i}\in\Delta(\Psi_{-i})$ under which their rankings $\succsim_{\theta_i,\lambda_{\theta_i}}$ all agree. Let $\Xi_i^0$ consist of all nonempty subsets of $\Theta_i$, and let $\Xi_i^{k+1}$ consist of those $\Psi_i\in\Xi_i^k$ that at least one $\Psi_{-i}$ with $\Psi_j\in\Xi_j^k$ for all $j\ne i$ does not separate. Write $\theta_i\sim\theta_i'$ if $\{\theta_i,\theta_i'\}\in\Xi_i^k$ for all $k$.
- **Robust measurability.** $f(\theta_i,\theta_{-i})=f(\theta_i',\theta_{-i})$ for all $i$ and $\theta_{-i}$ whenever $\theta_i\sim\theta_i'$.

**Theorem (Bergemann and Morris 2009).** Assume no complete indifference: for every agent, own payoff type, and belief over the other payoff types, some two lotteries have different interim utilities. Robust virtual implementation implies ex post incentive compatibility and robust measurability. These conditions are also sufficient under the uniform economic property: with $\bar y$ the lottery that gives all outcomes in $Y$ the same probability, there are lotteries $z_1,\ldots,z_n$ such that, at every payoff profile $\theta$, $u_i(z_i,\theta)>u_i(\bar y,\theta)$ and $u_j(z_i,\theta)\le u_j(\bar y,\theta)$ for every $j\ne i$.

**Remark.** Both types have to rank the lotteries alike under beliefs on sets of types that are inseparable themselves; equal average rankings under arbitrary beliefs are not enough. Let agent $1$ have a type $t\in\{0,1\}$ and agent $2$ a type $s\in\{0,1\}$. Outcomes are pairs of bits $(l,x)$, agent $2$ gets $1$ if $l=s$, and agent $1$ gets $1$ if $x\equiv t+s$ modulo $2$; otherwise they get $0$. (Three more outcomes with the constant utilities $(0,0)$, $(2,0)$ and $(0,2)$ make the assumptions of the theorem hold.) If $s$ is uniform, both types of agent $1$ rank all lotteries alike. But the types of agent $2$ are separated in the first round, and then those of agent $1$ are too. Accordingly the rule $(s,t+s)$ is implemented exactly: let the agents report $t'$ and $s'$ and choose $(s',t'+s')$.

## Depends on

- [Virtual implementation](virtual-implementation.md)

## Proof depends on

None.

## Expansion

- Robust virtual implementation is equivalent to virtual implementation in rationalizable strategies of the mechanism, since rationalizable messages are exactly those played in some equilibrium of some type space.
- Necessity of ex post incentive compatibility: degenerate type spaces in which each agent is certain of the others' payoff types force truth to be an ex post best response; necessity of robust measurability: inseparable types can always choose the same rationalizable messages.
- Sufficiency: a mechanism mixing $f$ applied to reports with small-probability lottery tests that, round by round, make every report that is separated from the truth strictly worse, until only reports inseparable from the truth remain. In each round the test lottery that an agent chooses may depend on the others' messages of the round before; so the tests can use what has been separated already.

## Sources

- [Bergemann and Morris, Robust Virtual Implementation, reprinted in Robust Mechanism Design (World Scientific, 2012)](https://doi.org/10.1142/9789814374590_0008)
- [The article of 2009](https://economics.mit.edu/sites/default/files/2026-02/paper_63_Robust_Virtual_Implementation.pdf): Assumption 1, Definitions 1, 2 and 6 to 9, Theorem 2 and Corollary 1
