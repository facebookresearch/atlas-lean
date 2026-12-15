# Componentwise bound for approximate value iteration

The loss $V^* - V^{\pi_n}$ of the policy greedy with respect to the $n$-th approximate value iterate is bounded, state by state and at every stage, by a discounted combination of the absolute approximation errors and of the initial error, transported by products of transition matrices; in the limit, by the approximation errors alone.

Let $X$ and $A$ be the finite nonempty state and action sets of a Markov decision process, with transition probabilities $p(x, a, y) \ge 0$ satisfying $\sum_{y \in X} p(x, a, y) = 1$ for each $(x, a)$, deterministic rewards $r(x, a, y)$ received on the transitions $(x, a) \to y$, and a discount factor $\gamma \in [0, 1)$. For a policy $\pi : X \to A$, write $P^\pi$ for the matrix with entries $P^\pi(x, y) = p(x, \pi(x), y)$ and $V^\pi$ for the value of $\pi$; $V^*$ is the optimal value, and $T$ is the Bellman operator, $TW(x) = \max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for $W : X \to \mathbb{R}$. These are the values and Bellman operators of the linked pages for the one-step expected reward $\bar r(x, a) = \sum_{y \in X} p(x, a, y)\, r(x, a, y)$: $TW(x) = \max_{a \in A}\bigl[\bar r(x, a) + \gamma \sum_{y \in X} p(x, a, y) W(y)\bigr]$. A policy $\pi$ is greedy with respect to $W$ if $\pi(x) \in \arg\max_{a \in A} \sum_{y \in X} p(x, a, y)\bigl[r(x, a, y) + \gamma W(y)\bigr]$ for every $x \in X$. Fix an approximation operator $\mathcal{A} : \mathbb{R}^X \to \mathbb{R}^X$ and an initial value $V_0 : X \to \mathbb{R}$, let $V_{n+1} = \mathcal{A} T V_n$ for $n \ge 0$ be the approximate value iterates, and for each $n$ let $\pi_n$ be a policy greedy with respect to $V_n$. Let $\varepsilon_k = T V_k - V_{k+1}$ be the approximation error at stage $k$, $\lvert \varepsilon_k \rvert$ the vector of its absolute values, and $\pi^*$ a policy greedy with respect to $V^*$. Then:

1. for every $n \ge 0$, componentwise,

    $$
    \begin{aligned}
    V^* - V^{\pi_n} \le (I - \gamma P^{\pi_n})^{-1} \Bigl\{ &\sum_{k=0}^{n-1} \gamma^{n-k} \Bigl[\bigl(P^{\pi^*}\bigr)^{n-k} + P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}}\Bigr] \lvert \varepsilon_k \rvert \\
    &+ \gamma^{n+1} \Bigl[\bigl(P^{\pi^*}\bigr)^{n+1} + P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_0}\Bigr] \lvert V^* - V_0 \rvert \Bigr\},
    \end{aligned}
    $$

    where the sum is empty for $n = 0$;
2. componentwise,

    $$
    \limsup_{n \to \infty}\, \bigl(V^* - V^{\pi_n}\bigr) \le \limsup_{n \to \infty}\, (I - \gamma P^{\pi_n})^{-1} \sum_{k=0}^{n-1} \gamma^{n-k} \Bigl[\bigl(P^{\pi^*}\bigr)^{n-k} + P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}}\Bigr] \lvert \varepsilon_k \rvert,
    $$

    where both limits superior are taken state by state in $[-\infty, +\infty]$.

Here $I$ is the identity matrix and $(I - \gamma P^{\pi_n})^{-1}$ is the inverse of $I - \gamma P^{\pi_n}$.

The source prints the inequality of item 1 as (4.4), in the proof of Lemma 4.1, with $P^{\pi_n} P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_1}$ in place of $P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_0}$ in its last term, and the lower bound (4.3) with $P^{\pi_n} \cdots P^{\pi_1}$ in place of $P^{\pi_{n-1}} \cdots P^{\pi_0}$. The statement here corrects these index slips: the source's proof derives (4.3) "by induction" from $V^* - V_{k+1} \ge \gamma P^{\pi_k}(V^* - V_k) + \varepsilon_k$, which gives $V^* - V_n \ge \sum_{k=0}^{n-1} \gamma^{n-k-1} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}} \varepsilon_k + \gamma^n P^{\pi_{n-1}} \cdots P^{\pi_0}(V^* - V_0)$, and (4.4) follows from (4.2), this (4.3) and $V^* - V^{\pi_n} \le \gamma (I - \gamma P^{\pi_n})^{-1}(P^{\pi^*} - P^{\pi_n})(V^* - V_n)$, as in the source.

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
- [Value of a Markov reward process](../stochastic-policies-and-discounted-occupancy/mrp-value.md)
- [Nonnegative rewards have nonnegative values](../stochastic-policies-and-discounted-occupancy/mrp-value-nonneg.md)
- [Inverse Positive](../../../../LinearAlgebra/not-yet-classified/mul-vec-nonpos-imp-nonpos-iff-inv-nonneg.md)

## Sources

- R. Munos, *Performance Bounds in $L_p$-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://inria.hal.science/inria-00124685v1/document), Preliminaries (manuscript p. 4) and §4.1, Lemma 4.1, equation (4.1), and its proof with Lemma 4.2, equations (4.2)–(4.4) (manuscript pp. 6–7), which deduces (4.1) from (4.4) by taking the upper limit.
