# $L_p$ performance bounds for approximate value iteration

If every approximation error of approximate value iteration is at most $\varepsilon$ in the weighted norm $L_{p,\mu}$, the policies greedy with respect to the iterates are asymptotically within $\frac{2\gamma}{(1-\gamma)^2} C(\mu)^{1/p} \varepsilon$ of optimal in the supremum norm, and within $\frac{2\gamma}{(1-\gamma)^2} C_2(\nu, \mu)^{1/p} \varepsilon$ of optimal in $L_{p,\nu}$.

Let $X$ and $A$ be the finite nonempty state and action sets of a Markov decision process, with transition probabilities $p(x, a, y) \ge 0$ satisfying $\sum_{y \in X} p(x, a, y) = 1$ for each $(x, a)$, deterministic rewards $r(x, a, y)$ received on the transitions $(x, a) \to y$, and a discount factor $\gamma \in [0, 1)$. For a policy $\pi : X \to A$, write $P^\pi$ for the matrix with entries $P^\pi(x, y) = p(x, \pi(x), y)$ and $V^\pi$ for the value of $\pi$; $V^*$ is the optimal value, and $T$ is the Bellman operator, $TW(x) = \max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for $W : X \to \mathbb{R}$. These are the values and Bellman operators of the linked pages for the one-step expected reward $\bar r(x, a) = \sum_{y \in X} p(x, a, y)\, r(x, a, y)$: $TW(x) = \max_{a \in A}\bigl[\bar r(x, a) + \gamma \sum_{y \in X} p(x, a, y) W(y)\bigr]$. A policy $\pi$ is greedy with respect to $W$ if $\pi(x) \in \arg\max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for every $x \in X$. Fix an approximation operator $\mathcal{A} : \mathbb{R}^X \to \mathbb{R}^X$ and an initial value $V_0 : X \to \mathbb{R}$, let $V_{n+1} = \mathcal{A} T V_n$ for $n \ge 0$ be the approximate value iterates, and for each $n$ let $\pi_n$ be a policy greedy with respect to $V_n$. For a probability measure $\mu$ on $X$ and $p \ge 1$, the weighted $L_p$ seminorm of $u : X \to \mathbb{R}$ is $\|u\|_{p,\mu} = \bigl(\sum_{x \in X} \mu(x) \lvert u(x) \rvert^p\bigr)^{1/p}$, and $\|u\|_\infty = \max_{x \in X} \lvert u(x) \rvert$. Let $\mu$ and $\nu$ be probability measures on $X$, let $p \ge 1$ and $\varepsilon > 0$, and let $\varepsilon_n = V_{n+1} - T V_n$ be the approximation error at stage $n$ (only the norms of the $\varepsilon_n$ enter, so the opposite sign convention $\varepsilon_n = T V_n - V_{n+1}$ gives the same statement). Suppose that $\|\varepsilon_n\|_{p,\mu} \le \varepsilon$ for every $n \ge 0$. Then:

1. if the [transition concentration coefficient](transition-concentration-coefficient.md) $C(\mu)$ is finite,

    $$
    \limsup_{n \to \infty} \|V^* - V^{\pi_n}\|_\infty \le \frac{2\gamma}{(1-\gamma)^2}\, C(\mu)^{1/p}\, \varepsilon;
    $$

2. if the [second-order discounted future-state concentration coefficient](second-order-future-state-concentration-coefficient.md) $C_2(\nu, \mu)$ is finite,

    $$
    \limsup_{n \to \infty} \|V^* - V^{\pi_n}\|_{p,\nu} \le \frac{2\gamma}{(1-\gamma)^2}\, C_2(\nu, \mu)^{1/p}\, \varepsilon.
    $$

## Depends on

- [Transition concentration coefficient](transition-concentration-coefficient.md)
- [Second-order discounted future-state concentration coefficient](second-order-future-state-concentration-coefficient.md)
- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Bellman optimality operator](../../../heuristic-search-and-planning/value-iteration/bellman.md)
- [Bellman operator of a policy](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Value of a policy](../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Transition matrix of a stationary policy](../../../heuristic-search-and-planning/stochastic-shortest-path-problems/transition-matrix.md)

## Proof depends on

- [Componentwise bound for approximate value iteration](componentwise-bound-for-approximate-value-iteration.md)
- [Value of a Markov reward process](../stochastic-policies-and-discounted-occupancy/mrp-value.md)
- [The value is the discounted sum of expected rewards](../stochastic-policies-and-discounted-occupancy/tendsto-mrp-value.md)
- [Value of a constant reward](../stochastic-policies-and-discounted-occupancy/mrp-value-const.md)
- [Nonnegative rewards have nonnegative values](../stochastic-policies-and-discounted-occupancy/mrp-value-nonneg.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [The future distribution coefficient](the-future-distribution-coefficient.md)
- [Future Weight Ratio le coefficient](future-weight-ratio-le-coefficient.md)
- [Transition concentration coefficient](transition-concentration-coefficient.md)
- [Transition Concentration Coefficient le iff](transition-concentration-coefficient-le.md)

## Sources

- R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), §1 (the norms, manuscript pp. 1–2), Preliminaries (manuscript p. 4), §5.1, Definition 5.1 (manuscript p. 9), and §5.2, Theorem 5.2, equations (5.4) and (5.5) (manuscript p. 10), and its proof (manuscript pp. 10–11). Definition 5.1 takes $C(\mu)$ and $C_2(\nu, \mu)$ in $\mathbb{R}_+ \cup \{+\infty\}$, and remarks that, as these coefficients enter its bounds, the cases of interest are those where they are finite (manuscript p. 9); the bounds are stated here for finite coefficients, so that their right-hand sides need no convention for the product $0 \cdot (+\infty)$ at $\gamma = 0$.
