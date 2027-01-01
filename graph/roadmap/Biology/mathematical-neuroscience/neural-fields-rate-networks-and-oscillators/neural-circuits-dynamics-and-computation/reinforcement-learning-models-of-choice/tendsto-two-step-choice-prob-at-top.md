# Greedy choice in the two-step task at a large inverse temperature

Fix a real weight $w$, real transition weights $P$, real model-free action values $Q$, a [state](two-step-state.md) $s$ and an [action](two-step-action.md) $a$ of the two-step task. Let $m$ be the number of actions at which the [hybrid action value](two-step-net-value.md) $Q_{\mathrm{net}}(s, \cdot)$ is largest. As the inverse temperature $\beta$ tends to $\infty$, the [probability of choosing $a$ in $s$](two-step-choice-prob.md) tends to $1/m$ if $Q_{\mathrm{net}}(s, \cdot)$ is largest at $a$, and to $0$ otherwise. So the choice becomes greedy when a single action has the largest value, and uniform when both have it.

Source's version: when $\beta \to \infty$ the probability of the action with the highest expected
value tends to $1$.

## Sources

- W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".
