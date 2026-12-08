# A reward law that depends on the next state rules out a product kernel

Let $\mathsf{p}$
be a reward–transition kernel whose set of states $\mathcal{X}$ has measurable singletons, let
$(x, a)$ be a state–action pair, and let $x_1, x_2$ be next states with $P(x_1 \mid x, a) \ne 0$,
$P(x_2 \mid x, a) \ne 0$ and $\rho_{x,a,x_1} \ne \rho_{x,a,x_2}$. Then for no measure $\nu$ on
$\mathbb{R}$ is $\mathsf{p}(\cdot \mid x, a) = \nu \otimes P(\cdot \mid x, a)$, where
$P(\cdot \mid x, a)$ is the next-state law $T \mapsto \mathsf{p}(\mathbb{R} \times T \mid x, a)$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, for the independence of the reward and the transition; neither cited source states this result.
