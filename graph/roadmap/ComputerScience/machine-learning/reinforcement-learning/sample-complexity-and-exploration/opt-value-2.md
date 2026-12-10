# Optimal value of a model of a contextual decision process

Let $M$ be a model of a
contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose singletons are
measurable, and actions $\mathcal{A}$. Its optimal value $V_M(x)$ at a context
$x \in \mathcal{X}_{\ell + 1}$ is computed in $M$ by backward induction over the $H - \ell$
remaining steps: with $W_0 = 0$ and

$$
W_{k+1}(x) = \sup_{a \in \mathcal{A}} \Big( \mathbb{E}_{r \sim R(x, a)}[r] +
\mathbb{E}_{x' \sim P_{x,a}}[W_k(x')] \Big),
$$

$V_M(x) = W_{H - \ell}(x)$; in particular $V_M = 0$ on $\mathcal{X}_{H+1}$. The supremum is
Mathlib's `⨆` in $\mathbb{R}$, a maximum for finitely many actions and $0$ for none, and the
expectations are Bochner integrals, which for the bounded $W_k$ and the probability mass function
$P_{x,a}$ are the sums $\sum_{x'} P_{x,a}(x') W_k(x')$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Sections 2.1 and 2.2.
