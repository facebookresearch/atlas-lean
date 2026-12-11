# Conditional reward law of a reward–transition kernel

Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$, a state–action pair
$(x, a)$ and a next state $x'$. The measure $\rho_{x,a,x'}$ on $\mathbb{R}$ is the image under the
reward coordinate of $\mathsf{p}(\cdot \mid x, a)$ restricted to the set $\mathbb{R} \times \{x'\}$
and normalized by the mass of that set,

$$\mathsf{p}(\cdot \mid x, a)\big(\,\cdot\, \cap (\mathbb{R} \times \{x'\})\big)
  \,/\, \mathsf{p}(\mathbb{R} \times \{x'\} \mid x, a),$$

where $\mathsf{p}(\cdot \mid x, a)$ gives the outer measure of a set that need not be measurable;
that is $\rho_{x,a,x'} = \mathsf{p}(\cdot, x' \mid x, a) / P(x' \mid x, a)$. When $\{x'\}$ is
measurable and $P(x' \mid x, a) > 0$, $\rho_{x,a,x'}$ is the law of the reward under
$\mathsf{p}(\cdot \mid x, a)$ conditioned on the event that the next state is $x'$. Convention:
when $P(x' \mid x, a) = 0$, $\rho_{x,a,x'}$ is the zero measure, as conditioning on a set of
measure zero gives the zero measure.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the kernel $\mathsf{p}$; neither it nor M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1 defines this law.
