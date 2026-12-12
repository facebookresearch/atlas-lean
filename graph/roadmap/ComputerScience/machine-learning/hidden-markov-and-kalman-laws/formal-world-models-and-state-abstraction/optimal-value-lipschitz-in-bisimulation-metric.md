# Optimal value functions are Lipschitz in the bisimulation metric

Whenever the transition weight satisfies $c_T \ge \gamma$, the optimal discounted value function $V^*$ of a finite MDP is $(1 / c_R)$-Lipschitz with respect to the Ferns–Panangaden–Precup bisimulation pseudometric $d_\sim$.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process with discount factor $\gamma \in [0, 1)$, let $c_R > 0$ and $c_T \in (0, 1)$ satisfy $\gamma \le c_T$, and let $d_\sim$ be the unique Ferns–Panangaden–Precup bisimulation pseudometric.

Then the optimal value function $V^*$ of $\mathcal{M}$ satisfies, for all states $s, t \in S$,

$$
|V^*(s) - V^*(t)| \le \frac{1}{c_R}\, d_\sim(s, t).
$$

In particular, when $c_R = 1$ (rescaling the metric) and $c_T = \gamma$, $|V^*(s) - V^*(t)| \le d_\sim(s, t)$, and bisimilar states ($d_\sim(s, t) = 0$) have identical optimal values.

**Proof.** Run value iteration $V_0 \equiv 0$, $V_{k+1}(s) = \max_{a \in A} \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V_k(s')\bigr)$. The base case $|V_0(s) - V_0(t)| = 0 \le c_R^{-1} d_\sim(s, t)$ holds trivially. If $|V_k(u) - V_k(v)| \le c_R^{-1} d_\sim(u, v)$ for all $u, v$, then $c_R V_k$ is $1$-Lipschitz with respect to $d_\sim$, so Kantorovich–Rubinstein duality yields $|\mathbb{E}_{P(\cdot \mid s, a)}[V_k] - \mathbb{E}_{P(\cdot \mid t, a)}[V_k]| \le c_R^{-1} W_{1, d_\sim}(P(\cdot \mid s, a), P(\cdot \mid t, a))$. Using $\gamma \le c_T$ and the fixed-point equation $F(d_\sim) = d_\sim$ gives $|V_{k+1}(s) - V_{k+1}(t)| \le c_R^{-1} F(d_\sim)(s, t) = c_R^{-1} d_\sim(s, t)$. Letting $k \to \infty$ completes the proof.

## Depends on

- [Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric](bisimulation-operator-banach-fixed-point.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric](bisimulation-operator-banach-fixed-point.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)
- [Kantorovich–Rubinstein bound for real Lipschitz functions](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/enorm-integral-sub-le-mul-wasserstein-on.md)

## Sources

- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Theorem 3.15. <https://doi.org/10.1137/10080484X>
