# The KL-regularized reward objective is less than infinity

Let $X$ and $Y$ be finite types,
$Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability mass function on
$X$, $r : X \times Y \to \mathbb{R}$ a reward, and $\pi_{\mathrm{ref}}$ and $\pi$ policies, maps
assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$. Then for
every real $\beta \ge 0$ the KL-regularized reward objective $J_\beta(\pi)$ (`objective`) satisfies
$J_\beta(\pi) < \infty$, that is, $J_\beta(\pi) \in [-\infty, \infty)$.

## Sources

- the objective is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (3), and of M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 3.1.2, equation (3). These sections do not state the bound, which follows from the nonnegativity of the divergence.
