# Signaling, Screening and Durable-Monopoly Models

**Job-market signaling.** A worker has a productivity type $\theta\in\lbrace\theta_L,\theta_H\rbrace$ with $0\lt\theta_L\lt\theta_H$, and the type is $\theta_H$ with prior probability $\pi\in(0,1)$. The worker observes her type and chooses an education level $e\ge 0$. Competitive employers observe $e$, form a belief $\beta(e)\in[0,1]$ that the type is $\theta_H$, and pay the expected productivity $w(e)=\beta(e)\theta_H+\bigl(1-\beta(e)\bigr)\theta_L$. A worker of type $\theta$ receives $w(e)-c(e,\theta)$, where $c$ is continuous, $c(0,\theta)=0$, $c(\cdot,\theta)$ is strictly increasing and unbounded, and the **single-crossing condition** holds: $c(e',\theta)-c(e,\theta)$ is strictly decreasing in $\theta$ whenever $e'\gt e$.

A **perfect Bayesian equilibrium** consists of a (possibly mixed) education strategy for each type and a belief function $\beta$ such that each type's strategy is optimal given the wages $w(e)$, and $\beta$ is derived from the prior and the strategies by Bayes' rule at every education level chosen with positive probability. It is **separating** if the two types choose disjoint sets of education levels and **pooling** if they choose the same level. Write $u^*(\theta)$ for the equilibrium payoff of type $\theta$.

Education $e$ is **equilibrium dominated** for type $\theta$ if $\theta_H-c(e,\theta)\lt u^*(\theta)$, so that even the most favorable wage after $e$ leaves the type worse off than in equilibrium. An equilibrium **fails the intuitive criterion** of Cho and Kreps if there are an education level $e$ chosen with probability zero and a type $\theta$ such that $e$ is not equilibrium dominated for $\theta$ and $\theta$ strictly prefers $e$ to its equilibrium payoff under every wage $w(e)$ derived from a belief concentrated on the types for which $e$ is not equilibrium dominated. Otherwise it **satisfies the intuitive criterion**.

**Competitive insurance screening.** Each individual has wealth $W$ and suffers a loss $d\in(0,W)$ with probability $p\in\lbrace p_L,p_H\rbrace$, where $0\lt p_L\lt p_H\lt 1$; a fraction $\lambda\in(0,1)$ of the population is high risk. All individuals have the same von Neumann–Morgenstern utility $u$, strictly increasing and strictly concave. A **contract** $\alpha=(\alpha_1,\alpha_2)$ specifies a premium $\alpha_1$ and a net payment $\alpha_2$ in the event of a loss, giving expected utility and expected profit

$$
V(p,\alpha)=(1-p)\,u(W-\alpha_1)+p\,u(W-d+\alpha_2),\qquad \Pi(p,\alpha)=(1-p)\,\alpha_1-p\,\alpha_2.
$$

Risk-neutral firms offer contracts and each individual buys the contract she prefers among those offered. A **Rothschild–Stiglitz equilibrium** is a set of contracts such that, when individuals choose among them, no contract in the set makes negative expected profit, and no contract outside the set would make positive expected profit if it were offered in addition. An equilibrium is **pooling** if both types buy the same contract and **separating** otherwise.

**Durable-goods monopoly.** A seller with constant unit cost $c\ge 0$ faces a continuum of buyers of total mass one, each wanting one unit of a durable good. The buyers' valuations have distribution function $F$ with support $[\underline v,\bar v]$, where $c\le\underline v\lt\bar v$: the mass of buyers with valuation at most $v$ is $F(v)$, and $F$ is continuous and strictly increasing on $[\underline v,\bar v]$ with $F(\underline v)=0$ and $F(\bar v)=1$. Time is discrete with period length $z\gt 0$, and seller and buyers discount by $\delta=e^{-\rho z}$ per period for an interest rate $\rho\gt 0$. In each period the seller posts a price, and each remaining buyer decides whether to buy; a buyer with valuation $v$ who buys in period $t$ at price $p_t$ receives $\delta^t(v-p_t)$, and the seller receives the discounted sum of $\delta^t(p_t-c)$ times the mass sold in period $t$. The **gap case** is $\underline v\gt c$ and the **no-gap case** is $\underline v=c$. The distribution satisfies the **Lipschitz condition at $\underline v$** if there are $L\gt 0$ and $\eta\in(0,\bar v-\underline v]$ such that $F(v)\ge(v-\underline v)/L$ for every $v\in[\underline v,\underline v+\eta]$; equivalently, the inverse demand $q\mapsto F^{-1}(1-q)$, which gives the valuation of the buyer at rank $q\in[0,1]$ when buyers are ordered by decreasing valuation, is Lipschitz at $q=1$. A subgame-perfect equilibrium is **stationary** if each buyer's decision whether to buy depends only on the current price.

## Depends on

- [Von Neumann–Morgenstern expected utility representation](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)
- [Existence of a mixed Nash equilibrium](../../../GameTheory/noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Sources

- Michael Spence, "Job Market Signaling", *The Quarterly Journal of Economics* 87(3):355–374, 1973, [doi:10.2307/1882010](https://doi.org/10.2307/1882010).
- In-Koo Cho and David M. Kreps, "Signaling Games and Stable Equilibria", *The Quarterly Journal of Economics* 102(2):179–221, 1987, [doi:10.2307/1885060](https://doi.org/10.2307/1885060).
- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326).
- Faruk Gul, Hugo Sonnenschein, and Robert Wilson, "Foundations of dynamic monopoly and the Coase conjecture", *Journal of Economic Theory* 39(1):155–190, 1986, [doi:10.1016/0022-0531(86)90024-4](https://doi.org/10.1016/0022-0531(86)90024-4).
