# Product reward–transition kernels

Let $\mathsf{p}$ be a reward–transition kernel with a
finite set of states $\mathcal{X}$ whose singletons are measurable (so every subset of
$\mathcal{X}$ is), let $(x, a)$ be a state–action pair, let $P(\cdot \mid x, a)$ be the
next-state law $T \mapsto \mathsf{p}(\mathbb{R} \times T \mid x, a)$ on $\mathcal{X}$, of masses
$P(x' \mid x, a)$, and let $\nu$ be a measure on $\mathbb{R}$. Then
$\mathsf{p}(\cdot \mid x, a) = \nu \otimes P(\cdot \mid x, a)$, so that the reward has law $\nu$
and is independent of the next state, if and only if $\rho_{x,a,x'} = \nu$ for every next state
$x'$ with $P(x' \mid x, a) > 0$. In particular, for a product kernel the conditional reward law
given each such next state is the law of the reward.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, assume that the reward is independent of the transition, which is the product form; neither cited source states the characterization.
