# SARSA(λ) action values after a trial

Let $\alpha$ and $\lambda$ be real numbers, let $Q(s, a)$ be real action values, and let a *trial* be a finite list of steps $(s_i, a_i, r_i)$, each a visited state, an action and a real reward. The *action values after the trial* are the [SARSA(λ) action values after the episode](sarsa-lambda-episode.md) with the same steps, learning rate $\alpha$ and trace decay $\lambda$, started from the values $Q$ and from eligibility traces equal to $0$. The traces are thus reset at the start of every trial.

## Sources

- introduced here, for the model-free learner of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there with traces set to $0$ at the beginning of each trial of the two-step task, and which attributes SARSA(λ) to G. A. Rummery and M. Niranjan (1994), its reference [52].
