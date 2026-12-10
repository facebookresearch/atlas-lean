# Witnessed model misfit is at most the average of per-context suprema

Let $M^\star$ (the
true model) and $M'$ be models of a contextual decision process on a countable set of contexts
$\mathcal{X}$ with measurable singletons and actions $\mathcal{A}$, let
$\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies, $h \in \mathbb{N}$, and let
$\mathcal{F}$ be a set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, all bounded
in absolute value by one constant $C$. Then

$$
\mathcal{W} \le \mathbb{E}_{x_h \sim \pi} \Big[ \sup_{f \in \mathcal{F}} \big(
\mathbb{E}_{M'_{x_h, a_h}} f(x_h, a_h, r, x') - \mathbb{E}_{M^\star_{x_h, a_h}}
f(x_h, a_h, r, x') \big) \Big], \qquad a_h = \pi'(x_h),
$$

where $\mathcal{W}$ is the witnessed model misfit, one test function for all contexts, and each
supremum on the right is taken in $\mathbb{R}$, so it is $0$ for empty $\mathcal{F}$.

## Sources

- derived here, for the witnessed model misfit of W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3, which takes one test function for all contexts.
