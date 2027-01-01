# Prediction errors of a trial of the two-step task

Let $\alpha$ and $\lambda$ be real numbers and let $Q(s, a)$ be real action values on the [states](two-step-state.md) and [actions](two-step-action.md) of the two-step task. In a trial the agent chooses an action $a_1$ in $s_A$ with reward $0$, reaches a second-stage state $s_2 \in \{s_B, s_C\}$, chooses an action $a_2$ there and receives a real reward $r_2$. The [SARSA(λ) temporal-difference errors](../../../../../ComputerScience/machine-learning/reinforcement-learning/stochastic-approximation-and-q-learning/stochastic-approximation-and-temporal-difference/sarsa-lambda-errors.md) of the trial, with learning rate $\alpha$, trace decay $\lambda$ and eligibility traces equal to $0$ at its start, are

$$
\delta_1 = Q(s_2, a_2) - Q(s_A, a_1) \qquad\text{and}\qquad \delta_2 = r_2 - Q(s_2, a_2),
$$

in terms of the values $Q$ before the trial.

## Sources

- W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".
