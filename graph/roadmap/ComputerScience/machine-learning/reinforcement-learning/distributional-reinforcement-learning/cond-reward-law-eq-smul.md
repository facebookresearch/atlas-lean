# Conditional reward laws of a reward–transition kernel as normalized slices

Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$.
For every state–action pair $(x, a)$ and next state $x'$,

$$\rho_{x,a,x'} = \frac{\mathsf{p}(\cdot, x' \mid x, a)}{P(x' \mid x, a)},$$

as measures on $\mathbb{R}$, with the division taken in $[0, \infty]$: when
$P(x' \mid x, a) = 0$, both sides are the zero measure.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the kernel $\mathsf{p}$, which does not state this result.
