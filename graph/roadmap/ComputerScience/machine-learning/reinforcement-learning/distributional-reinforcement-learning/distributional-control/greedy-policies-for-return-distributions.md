# Greedy policies for a return-distribution function

A stochastic policy is greedy for a return-distribution function when, in every state, its average of the mean returns over the actions is their maximum.

Let $\mathcal{X}$ be a set of states, not necessarily finite or nonempty, and $\mathcal{A}$ a finite nonempty set of actions. Let $\eta$ be a [return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md), a probability measure $\eta(x, a)$ on $\mathbb{R}$ for each $(x, a)$, with [mean vector](../mean.md) $m(\eta)(x, a) = \int z \, \eta(x, a)(dz)$. This is the Bochner integral: the expectation of $\eta(x, a)$ when that law has a finite first absolute moment, and $0$ otherwise. The set of greedy policies for $\eta$ is the set of [stochastic policies](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

$$\mathcal{G}_\eta = \Bigl\{ \pi : \sum_{a \in \mathcal{A}} \pi(a \mid x) \, m(\eta)(x,a) = \max_{a' \in \mathcal{A}} m(\eta)(x,a') \text{ for every } x \in \mathcal{X} \Bigr\}.$$

The source's setting, finitely many states and actions and return distributions with finite first moments, is a special case.

## Remarks

The source's claims beyond the statement above. Bellemare, Dabney and Munos introduce the set with "A greedy policy π for Z ∈ Z maximizes the expectation of Z." (Definition 2) and, of the expected Bellman optimality operator, write that "The maximization at x′ corresponds to some greedy policy." (Section 3.4). Rowland and coauthors select one greedy action, "a∗(x′) ∈ arg max_{a′∈A} E_{R∼η(x′,a′)}[R]" (Section 2.3).

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 3.4, Definition 2.
- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.1 (p. 2), "a finite state space $\mathcal{X}$, a finite action space $\mathcal{A}$"; Section 2.3 (the control operator with $a^*(x^\prime) \in \arg\max$).
