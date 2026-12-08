# Return-distribution function

Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty, and write $\mathscr{P}(\mathbb{R})$ for the set of Borel [probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}$. A *return-distribution function* is a family $\eta = (\eta^{(x,a)})_{(x,a) \in \mathcal{X} \times \mathcal{A}}$ of elements of $\mathscr{P}(\mathbb{R})$, one for each state–action pair; the set of them is $\mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$.

## Remarks

The source's claims beyond the statement above. Rowland, Bellemare, Dabney, Munos and Teh, Section 2.1 (p. 2): "We consider a Markov decision process (MDP) with a finite state space $\mathcal{X}$, a finite action space $\mathcal{A}$, and a transition kernel $p : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R} \times \mathcal{X})$ that defines a joint distribution over immediate reward and next state given a current state-action pair." Section 2.2 (p. 2): "Although Bellemare et al. [2017a] referred to the object $\eta_\pi$ as a *value distribution*, here we favour the more technically correct name *return distribution function*, to highlight that $\eta_\pi$ is a function mapping state-action pairs to probability distributions over returns."

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Sections 2.1 and 2.2 and the name "return distribution function".
