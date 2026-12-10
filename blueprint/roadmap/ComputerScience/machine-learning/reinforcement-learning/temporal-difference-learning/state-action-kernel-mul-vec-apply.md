# Two forms of the state–action transition operator of a stochastic policy

Let $M$ be a
Markov decision process with finitely many states $S$ and actions $A$ and real transition
values $P(x' \mid x, a)$, and let $\pi$ be a stochastic policy. For every Q-function
$Q : S \times A \to \mathbb{R}$ and every pair $(x, a)$, the product $P^\pi Q$ of the matrix
$P^\pi((x, a), (x', a')) = P(x' \mid x, a)\, \pi(a' \mid x')$ (`stateActionKernel`) and the
vector $Q$ satisfies
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$
and $(P^\pi Q)(x, a) = \sum_{x' \in S} P(x' \mid x, a)\, (\mathbb{E}_\pi Q)(x')$, where
$(\mathbb{E}_\pi Q)(x') = \sum_{a'} \pi(a' \mid x')\, Q(x', a')$.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2: Section 1 defines $P^\pi$ by the first double sum, and Section 2 writes $\mathbb{E}_\pi Q$. The source does not state the second form.
