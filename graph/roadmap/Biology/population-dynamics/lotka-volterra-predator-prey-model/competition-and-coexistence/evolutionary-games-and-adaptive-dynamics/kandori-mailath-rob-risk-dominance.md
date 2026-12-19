# Kandori-Mailath-Rob long-run equilibria select the risk-dominant equilibrium

With myopic better-reply adjustment and rare mutations, the long-run state of a large population playing a 2 × 2 coordination game is the risk-dominant equilibrium, even if the other is Pareto efficient.

Let a population of size $N$ play a symmetric $2 \times 2$ game with payoffs $a = u(A, A)$, $b = u(A, B)$, $c = u(B, A)$, $d = u(B, B)$, where $a > c$ and $d > b$ (two strict equilibria). The state $z \in \{0, \dots, N\}$ is the number of $A$-players; each period the state moves according to a Darwinian dynamics (strategies with higher average payoff do not lose players, strictly so when not all play the better strategy), after which each player independently mutates with probability $\varepsilon$.

**Theorem (Kandori, Mailath and Rob, 1993).** For each $\varepsilon > 0$ the process has a unique stationary distribution $\mu_\varepsilon$. If $A$ is risk dominant, $a - c > d - b$, then for all sufficiently large $N$

$$
\lim_{\varepsilon \to 0}\mu_\varepsilon(\{z = N\}) = 1,
$$

that is, the population spends almost all time with everyone playing $A$; symmetrically for $B$ if $d - b > a - c$. The selection is by comparing the sizes of the basins of attraction, measured by the numbers of mutations needed to escape them.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)
- [Convergence theorem for finite Markov chains](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Darwinian adjustment dynamics with mutations as a perturbed Markov chain.
2. Tree characterization of the limit of the stationary distributions as epsilon tends to 0.
3. Comparison of basin sizes and selection of the risk-dominant equilibrium for large N.

## Sources

- [M. Kandori, G. J. Mailath and R. Rob, *Learning, mutation, and long run equilibria in games*, Econometrica 61 (1993), 29-56](https://doi.org/10.2307/2951777)
