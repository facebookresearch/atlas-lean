# Witnessed model misfit as a one-sided discrepancy between two joint laws

Let
$M^\star$ (the true model) and $M'$ be models of a contextual decision process on a countable set
of contexts $\mathcal{X}$ with measurable singletons and a countable set of actions
$\mathcal{A}$ with measurable singletons, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be
deterministic policies and $h \in \mathbb{N}$. Let $J'$ and $J^\star$ be the joint laws of
$((x_h, a_h), (r, x'))$ where $x_h$ is the context reached by running $\pi$ for $h$ steps in
$M^\star$, $a_h = \pi'(x_h)$, and $(r, x')$ is drawn from $M'_{x_h, a_h}$, respectively
$M^\star_{x_h, a_h}$ (the law of $(x_h, a_h)$ composed with the kernel
$(x, a) \mapsto R(x, a) \circ P_{x,a}$ of the model). Both have the law of $(x_h, a_h)$ as their
first marginal, and for every set $\mathcal{F}$ of measurable functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, each
bounded, the witnessed model misfit is

$$
\mathcal{W} = \sup_{f \in \mathcal{F}} \big( \mathbb{E}_{J'} f - \mathbb{E}_{J^\star} f \big),
$$

the supremum of the signed differences, a one-sided discrepancy between $J'$ and $J^\star$, taken
in $[-\infty, \infty]$. When $\mathcal{F}$ is symmetric ($f \in \mathcal{F} \Rightarrow
-f \in \mathcal{F}$), it is also
$\sup_{f \in \mathcal{F}} |\mathbb{E}_{J'} f - \mathbb{E}_{J^\star} f|$, for nonempty
$\mathcal{F}$ the integral probability metric between $J'$ and $J^\star$ defined by
$\mathcal{F}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4: the integral probability metrics of symmetric classes and the paragraph after Definition 3.
