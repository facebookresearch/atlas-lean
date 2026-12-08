# Reward independent of the next state in a reward–transition kernel

Let $\mathsf{p}$ be
a reward–transition kernel with a finite set of states $\mathcal{X}$ whose singletons are
measurable, and let $(x, a)$ be a state–action pair. Under $\mathsf{p}(\cdot \mid x, a)$, the
reward and the next state, the two coordinates of $\mathbb{R} \times \mathcal{X}$, are
independent random variables if and only if, for every next state $x'$ with
$P(x' \mid x, a) > 0$, the conditional reward law $\rho_{x,a,x'}$ is the law of the reward, the
marginal $B \mapsto \mathsf{p}(B \times \mathcal{X} \mid x, a)$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, assume that the reward is independent of the transition; neither cited source states this characterization.
