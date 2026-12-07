# Optimal action value of a model of a contextual decision process

Let $M$ be a model of a
contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose singletons are
measurable, and actions $\mathcal{A}$, with value $W_k$ after $k$ remaining steps as in its
optimal value. Its optimal action value at a context $x \in \mathcal{X}_{\ell + 1}$ and an action
$a$ is

$$
Q_M(x, a) = \mathbb{E}_{r \sim R(x, a)}[r] + \mathbb{E}_{x' \sim P_{x,a}}[W_{H - \ell - 1}(x')]
$$

for $\ell < H$, and $Q_M(x, a) = 0$ on the last level $\mathcal{X}_{H+1}$. The expectations are
Bochner integrals.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2, which leave $Q_M$ on $\mathcal{X}_{H+1}$ undefined.
