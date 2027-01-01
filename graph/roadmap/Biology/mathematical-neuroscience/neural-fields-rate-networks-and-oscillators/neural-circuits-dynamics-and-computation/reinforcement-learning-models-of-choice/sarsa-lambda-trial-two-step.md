# Action values after a trial of the two-step task

Let $\alpha$ and $\lambda$ be real numbers and let $Q(s, a)$ be real action values on the [states](two-step-state.md) and [actions](two-step-action.md) of the two-step task. In a trial the agent chooses an action $a_1$ in $s_A$ with reward $0$, reaches a second-stage state $s_2 \in \{s_B, s_C\}$, chooses an action $a_2$ there and receives a real reward $r_2$. With the [prediction errors](sarsa-lambda-errors-two-step.md) $\delta_1 = Q(s_2, a_2) - Q(s_A, a_1)$ and $\delta_2 = r_2 - Q(s_2, a_2)$, the [SARSA(λ) action values after the trial](../../../../../ComputerScience/machine-learning/reinforcement-learning/stochastic-approximation-and-q-learning/stochastic-approximation-and-temporal-difference/sarsa-lambda-trial.md), for learning rate $\alpha$ and trace decay $\lambda$, are

- $Q(s_A, a_1) + \alpha\delta_1 + \alpha\lambda\delta_2$ at $(s_A, a_1)$;
- $Q(s_2, a_2) + \alpha\delta_2$ at $(s_2, a_2)$;
- $Q(s, a)$ at every other pair $(s, a)$.

So the first-stage value receives the second-stage error weighted by $\lambda$.

## Sources

- W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which states that both values are updated at the second stage, the first-stage value with the second-stage error weighted by $\lambda$.
