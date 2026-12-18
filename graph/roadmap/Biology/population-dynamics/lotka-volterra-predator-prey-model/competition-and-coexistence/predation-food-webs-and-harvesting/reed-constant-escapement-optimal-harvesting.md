# Reed's optimality of constant escapement in stochastic harvesting

For a fish stock with random multiplicative recruitment and linear harvest revenue, the policy maximizing expected discounted net revenue is constant escapement: harvest down to a fixed level, never below.

Let recruitment satisfy $R_{t+1} = Z_tg(S_t)$, where escapement $S_t = R_t - H_t \in [0, R_t]$, $Z_t$ are i.i.d. positive with $\mathbb{E}Z_t = 1$, and $g$ is $C^1$, increasing, concave with $g(0) = 0$. Harvesting from $R$ down to $S$ yields net revenue $\int_S^R (p - c(x))\,dx$ with price $p > 0$ and nonincreasing unit cost $c$, and future revenue is discounted by $\alpha \in (0, 1)$.

**Theorem (Reed, 1979).** Under regularity conditions ensuring an interior optimum, the policy maximizing expected total discounted net revenue is a constant-escapement policy: $S_t = \min(R_t, S^*)$, where $S^*$ solves

$$
\alpha\,g'(S^*)\,\mathbb{E}\Bigl[Z\bigl(p - c(Zg(S^*))\bigr)\Bigr] = p - c(S^*).
$$

With zero harvesting cost this reduces to $\alpha g'(S^*) = 1$, the deterministic golden rule; with stock-dependent costs Reed shows the stochastic optimal escapement is at least the deterministic one under stated conditions.

## Depends on

None.

## Proof depends on

- [Bellman optimality equation](../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The stochastic stock–recruitment harvesting model and its dynamic programming formulation.
2. Concavity of the value function and the first-order condition characterizing the optimal escapement.
3. Optimality of constant escapement and comparison with the deterministic optimum.

## Sources

- [W. J. Reed, *Optimal escapement levels in stochastic and deterministic harvesting models*, J. Environ. Econ. Manag. 6 (1979), 350-363](https://doi.org/10.1016/0095-0696%2879%2990014-7)
