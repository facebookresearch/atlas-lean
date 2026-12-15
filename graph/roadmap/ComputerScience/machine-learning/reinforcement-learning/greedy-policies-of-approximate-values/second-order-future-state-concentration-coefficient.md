# Second-order discounted future-state concentration coefficient

The second-order discounted future-state concentration coefficient $C_2(\nu, \mu)$ weights the future distribution concentration coefficients $c(m)$ by $(1-\gamma)^2 m \gamma^{m-1}$.

Let $X$ and $A$ be the finite nonempty state and action sets of a Markov decision process with transition probabilities $p(x, a, y) \ge 0$ satisfying $\sum_{y \in X} p(x, a, y) = 1$ for each $(x, a)$, let $\gamma \in [0, 1)$, and let $\nu$ and $\mu$ be probability measures on $X$. For each integer $m \ge 1$, let $c(m) \in [0, +\infty]$ be the [future distribution concentration coefficient](the-future-distribution-coefficient.md) at time $m$, the maximum over policies $\pi_1, \dots, \pi_m : X \to A$ and states $y \in X$ of $(\nu P^{\pi_1} P^{\pi_2} \cdots P^{\pi_m})(y)/\mu(y)$, with $0/0 = 0$ and $u/0 = +\infty$ for $u > 0$. The second-order discounted future-state distribution concentration coefficient is the extended nonnegative real

$$
C_2(\nu, \mu) = (1 - \gamma)^2 \sum_{m \ge 1} m \gamma^{m-1} c(m) \in [0, +\infty],
$$

a series of terms in $[0, +\infty]$, with $\gamma^0 = 1$, so that $C_2(\nu, \mu) = c(1)$ when $\gamma = 0$.

## Depends on

- [The future distribution coefficient](the-future-distribution-coefficient.md)
- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)

## Proof depends on

None.

## Sources

- R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), §5.1, Definition 5.1, equation (5.3) (manuscript p. 9).
