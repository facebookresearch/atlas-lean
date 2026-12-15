# Componentwise bound for approximate value iteration

The asymptotic loss $V^* - V^{\pi_n}$ of the policies greedy with respect to the approximate value iterates is bounded, state by state, by a discounted combination of the absolute approximation errors, transported by products of transition matrices.

Let $X$ and $A$ be the finite nonempty state and action sets of a Markov decision process, with transition probabilities $p(x, a, y) \ge 0$ satisfying $\sum_{y \in X} p(x, a, y) = 1$ for each $(x, a)$, deterministic rewards $r(x, a, y)$ received on the transitions $(x, a) \to y$, and a discount factor $\gamma \in [0, 1)$. For a policy $\pi : X \to A$, write $P^\pi$ for the matrix with entries $P^\pi(x, y) = p(x, \pi(x), y)$ and $V^\pi$ for the value of $\pi$; $V^*$ is the optimal value, and $T$ is the Bellman operator, $TW(x) = \max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for $W : X \to \mathbb{R}$. A policy $\pi$ is greedy with respect to $W$ if $\pi(x) \in \arg\max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for every $x \in X$. Fix an approximation operator $\mathcal{A} : \mathbb{R}^X \to \mathbb{R}^X$ and an initial value $V_0 : X \to \mathbb{R}$, let $V_{n+1} = \mathcal{A} T V_n$ for $n \ge 0$ be the approximate value iterates, and for each $n$ let $\pi_n$ be a policy greedy with respect to $V_n$. Let $\varepsilon_n = T V_n - V_{n+1}$ be the approximation error at stage $n$, $\lvert \varepsilon_n \rvert$ the vector of its absolute values, and $\pi^*$ a policy greedy with respect to $V^*$. Then, componentwise,

$$
\limsup_{n \to \infty}\, \bigl(V^* - V^{\pi_n}\bigr) \le \limsup_{n \to \infty}\, (I - \gamma P^{\pi_n})^{-1} \sum_{k=0}^{n-1} \gamma^{n-k} \Bigl[\bigl(P^{\pi^*}\bigr)^{n-k} + P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}}\Bigr] \lvert \varepsilon_k \rvert,
$$

where $I$ is the identity matrix, $(I - \gamma P^{\pi_n})^{-1}$ is the inverse of $I - \gamma P^{\pi_n}$, and both limits superior are taken state by state in $[-\infty, +\infty]$.

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Bellman optimality operator](../../../heuristic-search-and-planning/value-iteration/bellman.md)
- [Bellman operator of a policy](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Value of a policy](../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Transition matrix of a stationary policy](../../../heuristic-search-and-planning/stochastic-shortest-path-problems/transition-matrix.md)

## Proof depends on

- [Bellman optimality operator](../../../heuristic-search-and-planning/value-iteration/bellman.md)
- [Bellman operator of a policy](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Value of a policy](../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Inverse Positive](../../../../LinearAlgebra/not-yet-classified/mul-vec-nonpos-imp-nonpos-iff-inv-nonneg.md)

## Sources

- R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), Preliminaries (manuscript p. 4), §4.1, Lemma 4.1, equation (4.1), and its proof with Lemma 4.2 (manuscript pp. 6–7).
