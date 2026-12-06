# Reward–transition kernel

Let $\mathcal{X}$ be a set of states carrying a
$\sigma$-algebra and $\mathcal{A}$ a set of actions, and give $\mathbb{R}$ its Borel sets and
$\mathbb{R} \times \mathcal{X}$ the product $\sigma$-algebra. A reward–transition kernel assigns to
each state–action pair $(x, a) \in \mathcal{X} \times \mathcal{A}$ a probability measure
$\mathsf{p}(\cdot \mid x, a)$ on $\mathbb{R} \times \mathcal{X}$, the joint law of the immediate
reward and the next state.

Neither $\mathcal{X}$ nor $\mathcal{A}$ need be finite, and the $\sigma$-algebra of $\mathcal{X}$
is arbitrary.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, which takes $\mathcal{X}$ and $\mathcal{A}$ finite and the kernel $\mathsf{p} : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R} \times \mathcal{X})$.
