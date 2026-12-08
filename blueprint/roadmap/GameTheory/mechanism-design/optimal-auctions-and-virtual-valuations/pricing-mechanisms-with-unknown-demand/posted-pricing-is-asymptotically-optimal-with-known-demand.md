# Posted pricing is asymptotically optimal with known demand

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md) with valuations drawn independently from a known $F$, let each buyer's purchase be $0$ or $1/n$ units, so that the expected demand at price $p$ is $D(p) = 1 - F(p)$ for every $n$, and let $R(X) = D^{-1}(X)\,X$ be the revenue function and $C : [0, 1] \to \mathbb{R}$ a continuous cost function. Let $p^*$ maximize $\pi(p) = p\,D(p) - C(D(p))$, $\pi^* = \pi(p^*)$ and $X^* = D(p^*)$, and suppose that for some $\gamma \in \mathbb{R}$

$$X^* \in \arg\max_{X \in [0,1]} [R(X) - \gamma X] \quad \text{and} \quad X^* \in \arg\max_{X \in [0,1]} [\gamma X - C(X)],$$

a separation of the graphs of $R$ and $C$ by a line through $X^*$, which holds when $R$ is concave and $C$ convex. Then for every $n$ the expected profit of every interim mechanism is at most $\pi^*$, while, with the buyers' valuations the first $n$ terms of an i.i.d. sequence, the profit from posting the price $p^*$ converges to $\pi^*$ almost surely as $n \to \infty$. Values are taken here to lie in a bounded interval $[0, \bar v]$, with a density continuous and positive on $[0, \bar v]$; the source allows $\bar v = \infty$.

## Proof sketch

Split the profit as $\mathbb{E}[\sum_i t_i - \gamma X] + \mathbb{E}[\gamma X - C(X)]$, with $X$ the quantity sold. For buyer $i$, scaling his purchase and payment by $n$ gives a one-buyer mechanism to which the posted-price bound with marginal cost $\gamma$ applies, so his contribution to the first term is at most $\tfrac{1}{n}\max_p (p - \gamma) D(p)$, and the first term is at most $\max_p (p - \gamma) D(p) = \max_{X} [R(X) - \gamma X]$ $= (p^* - \gamma)X^*$, using that $D$ is a continuous decreasing bijection from $[0, \bar v]$ onto $[0, 1]$ and the first separation condition. The second term is at most $\gamma X^* - C(X^*)$ by the second condition. Adding gives $p^* X^* - C(X^*) = \pi^*$. With the posted price, the quantity sold is $\tfrac{1}{n}\#\{i \le n : v_i > p^*\}$, which converges almost surely to $D(p^*)$ by the strong law, so the profit converges to $\pi^*$ by continuity of $C$.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

- [With constant marginal cost a posted price is optimal](with-constant-marginal-cost-a-posted-price-is-optimal.md)
- [Strong law of large numbers from the ergodic theorem](../../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Posted pricing is asymptotically optimal with known demand, general support](asymptotic-posted-pricing-with-general-support.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.C, Proposition 3 with its proof, condition (6) and footnote 14 (pp. 515–516).
