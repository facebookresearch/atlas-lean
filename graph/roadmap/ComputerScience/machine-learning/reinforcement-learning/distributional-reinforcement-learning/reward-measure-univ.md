# Total mass of the reward measures of a reward–transition kernel

Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For every
state–action pair $(x, a)$ and next state $x'$, $\mathsf{p}(\cdot, x' \mid x, a)$ is a finite
measure on $\mathbb{R}$ of total mass $P(x' \mid x, a)$:

$$\mathsf{p}(\mathbb{R}, x' \mid x, a) = P(x' \mid x, a) < \infty.$$

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the kernel $\mathsf{p}$, which does not state this result.
