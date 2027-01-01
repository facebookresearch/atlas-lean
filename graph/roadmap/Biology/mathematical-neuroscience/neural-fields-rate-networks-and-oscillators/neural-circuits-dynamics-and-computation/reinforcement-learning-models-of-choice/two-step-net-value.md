# Hybrid action values in the two-step task

Let $w$ be a real number, let $P(s' \mid s_A, a)$ be real transition weights from the first-stage state $s_A$, and let $Q(s, a)$ be real action values, those of the model-free learner, on the [states](two-step-state.md) and [actions](two-step-action.md) of the two-step task. The *hybrid action values* are

$$
Q_{\mathrm{net}}(s_A, a) = w\,Q_{\mathrm{MB}}(s_A, a) + (1 - w)\,Q(s_A, a)
$$

at the first stage, where $Q_{\mathrm{MB}}$ is the [model-based value](two-step-model-based-value.md) for $P$ and $Q$, and $Q_{\mathrm{net}}(s, a) = Q(s, a)$ at the second-stage states $s \in \{s_B, s_C\}$. Any real weight $w$ is allowed. In the model it lies in $[0, 1]$.

## Sources

- introduced here, for the values `Q_net` of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which are stated there for a weighting parameter `w` and with the model-free values at the second stage.
