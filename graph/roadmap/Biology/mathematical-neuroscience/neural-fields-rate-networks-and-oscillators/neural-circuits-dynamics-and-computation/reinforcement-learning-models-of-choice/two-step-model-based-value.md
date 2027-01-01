# Model-based first-stage value in the two-step task

Let $P(s' \mid s_A, a)$ be real transition weights from the first-stage state $s_A$, and let $Q(s, a)$ be real action values, those of the model-free learner, on the [states](two-step-state.md) and [actions](two-step-action.md) of the two-step task. The *model-based value* of an action $a$ at the first stage is

$$
Q_{\mathrm{MB}}(s_A, a) = P(s_B \mid s_A, a)\max_{b} Q(s_B, b) + P(s_C \mid s_A, a)\max_{b} Q(s_C, b),
$$

where $b$ ranges over the two actions. Any real weights are allowed. In the task they are the transition probabilities.

## Sources

- introduced here, for the model-based values of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which are stated there by Bellman's equation for the first-stage actions, with the transition probabilities known to the agent.
