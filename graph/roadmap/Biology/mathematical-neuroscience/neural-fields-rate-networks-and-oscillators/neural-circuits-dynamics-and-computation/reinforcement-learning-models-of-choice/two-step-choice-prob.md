# Hybrid softmax choice rule in the two-step task

Let the inverse temperature $\beta$ be a real number, and let $Q_{\mathrm{net}}$ be the [hybrid action values](two-step-net-value.md) for a real weight $w$, real transition weights $P$ and real model-free action values $Q$. In every [state](two-step-state.md) $s$, of either stage, the probability of choosing the [action](two-step-action.md) $a$ is the [softmax](../../../../../ComputerScience/machine-learning/attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md) of the values $\beta\,Q_{\mathrm{net}}(s, \cdot)$ at $a$,

$$
\pi_\beta(a \mid s) = \frac{\exp\big(\beta\,Q_{\mathrm{net}}(s, a)\big)}{\sum_{b} \exp\big(\beta\,Q_{\mathrm{net}}(s, b)\big)},
$$

where $b$ ranges over the two actions.

## Sources

- introduced here, for the decision rule of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there as the softmax rule at both stages, with inverse temperature `β`.
