# Mean reward of a reward–transition kernel

Let $\mathsf{p}$ be a reward–transition kernel
with states $\mathcal{X}$ and actions $\mathcal{A}$. The mean reward at a state–action pair
$(x, a)$ is

$$\bar r(x, a) = \int_{\mathbb{R} \times \mathcal{X}} r \, \mathsf{p}(dr, dx' \mid x, a).$$

Convention: the integral is the Bochner integral, which is $0$ when the reward $r$ is not
integrable against $\mathsf{p}(\cdot \mid x, a)$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2.1, use the expected reward function $\mathbb{E} R(x, a)$ of their random reward.
