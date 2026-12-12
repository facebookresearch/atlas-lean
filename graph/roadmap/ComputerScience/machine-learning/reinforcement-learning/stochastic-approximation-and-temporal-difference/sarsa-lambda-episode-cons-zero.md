# Without trace decay a step updates its own pair only

Let $\alpha$ be real, let $Q$ be
action values and $(s, a, r)$ the first step of an episode with further steps `rest`. With trace
decay $\lambda = 0$ and traces equal to $0$, the episode's SARSA(λ) updates (`sarsaLambdaEpisode`)
are those of the episode `rest` from the values $Q$ with $Q(s, a)$ replaced by
$Q(s, a) + \alpha\delta$, where $\delta = r + Q(s', a') - Q(s, a)$ for the next pair $(s', a')$, or
$\delta = r - Q(s, a)$ when the step is the last.

Source's version: in a trial of the two-step task, when $\lambda = 0$ only the values of the current
state get updated.

## Sources

- W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".
