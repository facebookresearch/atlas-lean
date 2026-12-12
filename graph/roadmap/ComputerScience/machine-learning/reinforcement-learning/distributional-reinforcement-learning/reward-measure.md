# Reward measure of a reward–transition kernel at a next state

Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For a state–action
pair $(x, a)$ and a next state $x' \in \mathcal{X}$, $\mathsf{p}(\cdot, x' \mid x, a)$ is the
image under the reward coordinate of the restriction of $\mathsf{p}(\cdot \mid x, a)$ to the set
$\mathbb{R} \times \{x'\}$: the measure on $\mathbb{R}$ given on Borel sets
$B \subseteq \mathbb{R}$ by

$$\mathsf{p}(B, x' \mid x, a) = \mathsf{p}(B \times \{x'\} \mid x, a),$$

the outer measure of the set $B \times \{x'\}$ under $\mathsf{p}(\cdot \mid x, a)$. When $\{x'\}$
is measurable, $\mathbb{R} \times \{x'\}$ is the event that the next state is $x'$, and
$\mathsf{p}(B, x' \mid x, a)$ is the probability that the reward lies in $B$ and the next state
is $x'$.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.3, equation (3), which integrates against $\mathsf{p}(dr, x' \mid x, a)$.
