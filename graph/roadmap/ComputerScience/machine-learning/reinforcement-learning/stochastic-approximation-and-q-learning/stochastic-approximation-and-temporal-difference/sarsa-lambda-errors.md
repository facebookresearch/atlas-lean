# SARSA(λ) temporal-difference errors of an episode

Let $\alpha$ and $\lambda$ be real numbers. Run [SARSA(λ) through an episode](sarsa-lambda-episode.md) with steps $(s_1, a_1, r_1), \ldots, (s_n, a_n, r_n)$, learning rate $\alpha$ and trace decay $\lambda$, from real action values $Q$ and real eligibility traces $e$. The *temporal-difference errors* of the episode are the list $\delta_1, \ldots, \delta_n$ with

$$
\delta_i = r_i + Q_i(s_{i+1}, a_{i+1}) - Q_i(s_i, a_i),
$$

where $Q_i$ are the action values current at step $i$, before the update of that step, and $0$ takes the place of $Q_i(s_{i+1}, a_{i+1})$ at the last step $i = n$. The empty episode has no errors.

## Sources

- introduced here, for the reward prediction errors $\delta_{i,t}$ of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which are stated there for the two stages of a trial of the two-step task, and which attributes SARSA(λ) to G. A. Rummery and M. Niranjan (1994), its reference [52].
