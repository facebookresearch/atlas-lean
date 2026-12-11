# Reward–transition kernel

Let $\mathcal{X}$ be a set of states carrying a
$\sigma$-algebra and $\mathcal{A}$ a set of actions, and give $\mathbb{R}$ its Borel sets and
$\mathbb{R} \times \mathcal{X}$ the product $\sigma$-algebra. A reward–transition kernel assigns to
each state–action pair $(x, a) \in \mathcal{X} \times \mathcal{A}$ a probability measure
$\mathsf{p}(\cdot \mid x, a)$ on $\mathbb{R} \times \mathcal{X}$, the joint law of the immediate
reward and the next state.

Neither $\mathcal{X}$ nor $\mathcal{A}$ need be finite, and the $\sigma$-algebra of $\mathcal{X}$
is arbitrary.

## Remarks

The source's claims beyond the statement above. Rowland, Bellemare, Dabney, Munos and Teh state: "We consider a Markov
decision process (MDP) with a finite state space $\mathcal{X}$, a finite action space $\mathcal{A}$, and a transition
kernel $p : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R} \times \mathcal{X})$ that defines a joint
distribution over immediate reward and next state given a current state-action pair." (Section 2.1, p. 2), and they
take "$\gamma \in [0, 1)$ is the discount factor" (Section 2.2, p. 2). Bellemare, Dabney and Munos state: "We model this
interaction as a time-homogeneous Markov Decision Process $(\mathcal{X}, \mathcal{A}, R, P, \gamma)$. As usual,
$\mathcal{X}$ and $\mathcal{A}$ are respectively the state and action spaces, $P$ is the transition kernel
$P(\cdot \mid x, a)$, $\gamma \in [0, 1]$ is the discount factor, and $R$ is the reward function, which in this work we
explicitly treat as a random variable." (Section 2, p. 2). A kernel whose reward is independent of the next state is
treated on the page [Product reward–transition kernels](../law-eq-prod-iff.md).

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional
  Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics
  (AISTATS 2018), arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.1 and Section 2.2 (p. 2).
- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the
  34th International Conference on Machine Learning (ICML 2017), arXiv:1707.06887v1,
  <https://arxiv.org/abs/1707.06887v1>: Section 2 (p. 2).
