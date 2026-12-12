# Law of the context reached by a policy in a contextual decision process

Let $M$ be a
model of a contextual decision process on contexts $\mathcal{X}$ and actions $\mathcal{A}$ and
$\pi : \mathcal{X} \to \mathcal{A}$ a deterministic policy. The law of the context $x_h$ reached
by running $\pi$ for $h$ steps in $M$ is the probability mass function on $\mathcal{X}$ given by
$x_0 \sim P_0$ and $x_{h+1} \sim P_{x_h, \pi(x_h)}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, where $x_h \sim \pi$ is reached after $h - 1$ steps in the numbering $1, \dots, H$.
