# Next-state masses of a reward–transition kernel

Let $\mathsf{p}$ be a reward–transition
kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For a state–action pair $(x, a)$ and a
next state $x'$, $P(x' \mid x, a)$ is the real number

$$P(x' \mid x, a) = \mathsf{p}(\mathbb{R}, x' \mid x, a)
  = \mathsf{p}(\mathbb{R} \times \{x'\} \mid x, a),$$

the total mass of $\mathsf{p}(\cdot, x' \mid x, a)$, that is the outer measure of the set
$\mathbb{R} \times \{x'\}$ under $\mathsf{p}(\cdot \mid x, a)$. When $\{x'\}$ is measurable, this
set is the event that the next state is $x'$, and $P(x' \mid x, a)$ is its probability, the
transition probability from $(x, a)$ to $x'$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2, write $P(\cdot \mid x, a)$ for the transition kernel of their MDP; neither cited source derives it from a joint kernel.
