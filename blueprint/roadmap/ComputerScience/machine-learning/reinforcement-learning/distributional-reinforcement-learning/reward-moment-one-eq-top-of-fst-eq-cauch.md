# Cauchy rewards give a reward–transition kernel an infinite first moment

Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$,
and let $(x, a)$ be a state–action pair at which the reward has a Cauchy law: the reward marginal
$B \mapsto \mathsf{p}(B \times \mathcal{X} \mid x, a)$ is the Cauchy distribution with location
$x_0 \in \mathbb{R}$ and scale $s > 0$, of density
$t \mapsto s / \bigl(\pi ((t - x_0)^2 + s^2)\bigr)$. Then $M_1 = \infty$, the reward $r$ is not
integrable against $\mathsf{p}(\cdot \mid x, a)$, so the integral
$\int r \, \mathsf{p}(dr, dx' \mid x, a)$ is undefined, and $\bar r(x, a) = 0$, the default
value of the Bochner integral that defines it.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the kernel $\mathsf{p}$; neither it nor M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1 states this result.
