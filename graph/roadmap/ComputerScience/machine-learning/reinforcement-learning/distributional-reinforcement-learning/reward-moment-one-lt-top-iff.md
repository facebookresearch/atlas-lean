# Finite first reward moment of a reward–transition kernel

Let $\mathsf{p}$ be a
reward–transition kernel with a finite set of states $\mathcal{X}$ and a finite set of actions
$\mathcal{A}$. Then $M_1 < \infty$ if and only if, for every state–action pair $(x, a)$, the
reward $r$ is integrable against $\mathsf{p}(\cdot \mid x, a)$. So when $M_1 < \infty$ the mean
reward $\bar r(x, a) = \int r \, \mathsf{p}(dr, dx' \mid x, a)$ is the integral of an integrable
function at every pair, and when $M_1 = \infty$ the reward is not integrable at some pair.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2.1, for the expected reward function; neither cited source states this result.
