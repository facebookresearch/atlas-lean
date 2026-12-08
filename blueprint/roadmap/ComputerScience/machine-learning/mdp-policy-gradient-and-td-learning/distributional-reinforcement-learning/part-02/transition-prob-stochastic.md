# The next-state masses of a reward–transition kernel form a stochastic MDP

Let
$\mathsf{p}$ be a reward–transition kernel with a finite set of states $\mathcal{X}$, whose
singletons are measurable (so every subset of $\mathcal{X}$ is), and a set of actions
$\mathcal{A}$, so that each set $\mathbb{R} \times \{x'\}$ is the event that the next state is
$x'$ and $P(x' \mid x, a)$ is its probability. For every reward function
$r : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, the Markov decision process on $\mathcal{X}$
and $\mathcal{A}$ with real entries, rewards $r(x, a)$ and the masses $P(x' \mid x, a)$ as
transition probabilities is stochastic: $0 \le P(x' \mid x, a)$ for all $x, a, x'$, and
$\sum_{x'} P(x' \mid x, a) = 1$ for all $x, a$.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the kernel $\mathsf{p}$, and M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2, for an MDP with a transition kernel $P(\cdot \mid x, a)$; neither states this result.
