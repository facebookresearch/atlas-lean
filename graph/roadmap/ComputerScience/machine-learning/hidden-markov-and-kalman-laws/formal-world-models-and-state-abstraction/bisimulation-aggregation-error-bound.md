# Value error of metric state aggregation in the bisimulation pseudometric

Aggregating states of a finite discounted MDP into clusters of bisimulation-metric diameter at most $\varepsilon$ yields a reduced abstract MDP whose optimal value differs from $V^*$ by at most $\varepsilon / (c_R(1 - \gamma))$.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite discounted MDP with $\gamma \in [0, 1)$, let $c_R > 0$ and $c_T \in (0, 1)$ satisfy $\gamma \le c_T$, and let $d_\sim$ be its Ferns–Panangaden–Precup bisimulation pseudometric. Let $\phi : S \to \bar{S}$ partition $S$ into nonempty clusters of $d_\sim$-diameter at most $\varepsilon \ge 0$ (meaning $d_\sim(s_1, s_2) \le \varepsilon$ whenever $\phi(s_1) = \phi(s_2)$), and let $\mathcal{M}_\phi$ be the aggregated MDP formed by averaging rewards and cluster transitions over each fiber $\phi^{-1}(\bar{s})$ with positive weights summing to $1$.

Then the optimal value function $V^*_{\mathcal{M}_\phi}$ of the aggregated MDP satisfies, for every $s \in S$,

$$
\bigl|V^*_{\mathcal{M}}(s) - V^*_{\mathcal{M}_\phi}(\phi(s))\bigr| \le \frac{\varepsilon}{c_R(1 - \gamma)},
$$

and the lifted greedy policy $\pi^*_\phi(s) = \bar{\pi}^*(\phi(s))$ has suboptimality $V^*_{\mathcal{M}}(s) - V^{\pi^*_\phi}_{\mathcal{M}}(s) \le \frac{2\varepsilon}{c_R(1 - \gamma)^2}$.

**Proof outline.** For every $s \in S$, $a \in A$, and $t$ in the same cluster as $s$, the fixed-point equation for $d_\sim$ and $(1/c_R)$-Lipschitzness of $V^*_{\mathcal{M}}$ give $|r(s, a) - r(t, a)| + \gamma |\mathbb{E}_{P(\cdot \mid s, a)}[V^*_{\mathcal{M}}] - \mathbb{E}_{P(\cdot \mid t, a)}[V^*_{\mathcal{M}}]| \le c_R^{-1} d_\sim(s, t) \le \varepsilon / c_R$. Averaging over $t \in \phi^{-1}(\phi(s))$ bounds the one-step Bellman residual of $V^*_{\mathcal{M}}$ under the abstract Bellman operator by $\varepsilon / c_R$; the $\gamma$-contraction fixed-point perturbation bound then yields the factor $(1 - \gamma)^{-1}$.

## Depends on

- [Optimal value functions are Lipschitz in the bisimulation metric](optimal-value-lipschitz-in-bisimulation-metric.md)
- [Li–Walsh–Littman hierarchy of exact MDP state abstractions](li-walsh-littman-state-abstraction-hierarchy.md)

## Proof depends on

- [Optimal value functions are Lipschitz in the bisimulation metric](optimal-value-lipschitz-in-bisimulation-metric.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Sources

- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Section 5 (state aggregation error bounds). <https://doi.org/10.1137/10080484X>
