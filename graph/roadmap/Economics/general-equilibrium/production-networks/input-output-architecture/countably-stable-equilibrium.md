# Countably stable equilibrium

In the environment of [random techniques and supply chains](random-techniques-and-supply-chains.md), with set of techniques $\Phi$, the wage $w$ and the household's CES demand:

- *Arrangements.* A *contract* for a technique $\varphi$ is a pair $(x(\varphi), T(\varphi))$: a quantity of good $s(\varphi)$ sold to $b(\varphi)$, and a payment from buyer to supplier. An *arrangement* assigns a contract to every technique.
- *Payoffs.* Write $U_j = \{\varphi : b(\varphi) = j\}$ and $D_j = \{\varphi : s(\varphi) = j\}$. Given an arrangement, entrepreneur $j$ chooses a price $p_j$, consumption sales $c_j$ and labor $l(\varphi)$ for $\varphi \in U_j$ to maximize

    $$\Pi_j = p_jc_j + \sum_{\varphi \in D_j}T(\varphi) - \sum_{\varphi \in U_j}\bigl(T(\varphi) + wl(\varphi)\bigr),$$

    subject to the household's demand and to

    $$c_j + \sum_{\varphi \in D_j}x(\varphi) \le \sum_{\varphi \in U_j}\frac{z(\varphi)x(\varphi)^{\alpha}l(\varphi)^{1-\alpha}}{\alpha^{\alpha}(1-\alpha)^{1-\alpha}}.$$

- *Feasibility.* An allocation is *resource feasible* if these goods constraints hold and total labor is at most $L$. It is *chain feasible* if it has a supply chain representation, splitting production across the supply chains $\omega$ through each technique, in which every chain's consumption satisfies

    $$c(\omega) \le \liminf_{k\to\infty}\prod_{n=0}^k\Bigl(\frac{z_n(\omega)\,l_n(\omega)^{1-\alpha}}{\alpha^{\alpha}(1-\alpha)^{1-\alpha}}\Bigr)^{\alpha^n}.$$

- *Deviations.* A *deviation* by a coalition $J$ of entrepreneurs drops any contracts that involve a member of $J$, and alters the terms of contracts whose buyer and supplier are both in $J$. It is *dominating* if it gives every member a weakly higher payoff and some member a strictly higher one.
- *Equilibrium.* An *$N$-stable equilibrium* is an arrangement, entrepreneurs' choices and a wage such that:
    - the household optimizes;
    - each entrepreneur optimizes given the arrangement;
    - labor and final-goods markets clear;
    - no coalition of cardinality at most $N$ has a dominating deviation;
    - the allocation is feasible.

*Pairwise stability* is the case $N = 2$, and *countable stability* allows every countable coalition.

**Derived objects.** Let $\lambda_j$ be $j$'s marginal cost, the multiplier on its goods constraint, and let $q_j = w/\lambda_j$ be its *efficiency*. Write $Q = \bigl(\int_0^1q_j^{\varepsilon-1}dj\bigr)^{1/(\varepsilon-1)}$. For a technique $\varphi$, let $\tau(\varphi) = T(\varphi) - \lambda_{s(\varphi)}x(\varphi)$ be the transfer of surplus to the supplier, and let $S(\varphi)$ be the surplus the technique generates: the total loss in the entrepreneurs' profits from sales to the household if no supply chain through $\varphi$ could be used.

## Depends on

- [Random techniques and supply chains](random-techniques-and-supply-chains.md)

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 2.1 (arrangements and payoffs, equations (2)–(3)), Section 2.2 (resource and chain feasibility, equation (4)), Section 2.3 (coalitions, dominating deviations and $N$-stable equilibrium), Sections 2.4–2.5 (efficiency and surplus). Pages 565–572.
