# Witnessed model misfit in a contextual decision process

Let $M^\star$ (the true model)
and $M'$ be models of a contextual decision process on contexts $\mathcal{X}$, whose singletons
are measurable, and actions
$\mathcal{A}$, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies, $h \in
\mathbb{N}$, and $\mathcal{F}$ a set of functions $\mathcal{X} \times \mathcal{A} \times
\mathbb{R} \times \mathcal{X} \to \mathbb{R}$. The model misfit of $M'$ witnessed by $\pi$ at step
$h$ is

$$
\mathcal{W} = \sup_{f \in \mathcal{F}} \mathbb{E}_{x_h \sim \pi} \Big[
\mathbb{E}_{(r, x') \sim M'_{x_h, a_h}} f(x_h, a_h, r, x') -
\mathbb{E}_{(r, x') \sim M^\star_{x_h, a_h}} f(x_h, a_h, r, x') \Big], \qquad a_h = \pi'(x_h),
$$

where $x_h$ is the context reached by running $\pi$ for $h$ steps in $M^\star$ from its initial
distribution, and $(r, x') \sim M_{x,a}$ draws $r \sim R(x, a)$ and $x' \sim P_{x,a}$
independently. The supremum is taken in $[-\infty, \infty]$, so it is $-\infty$ for empty
$\mathcal{F}$, and the expectations are Bochner integrals, $0$ for a function that is not
integrable. For models $M$ and $M'$ with optimal policies $\pi_M$ and $\pi_{M'}$, the misfit
$\mathcal{W}(M, M', h; \mathcal{F})$ is the value at $\pi = \pi_M$ and $\pi' = \pi_{M'}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3, Eq. (2), where step $h$ is numbered $h + 1$.
