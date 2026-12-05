# Absolute continuity criterion for the KL-regularized reward objective

Let $X$ and $Y$ be
finite types, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability
mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, and $\pi_{\mathrm{ref}}$ and $\pi$
policies, maps assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$.
Then for every real $\beta > 0$ the KL-regularized reward objective $J_\beta(\pi)$ (`objective`)
satisfies $J_\beta(\pi) > -\infty$ exactly when $\pi(\cdot \mid x)$ is absolutely continuous with
respect to $\pi_{\mathrm{ref}}(\cdot \mid x)$, as laws on $Y$, for every prompt $x$ with
$\rho(x) > 0$.

## Sources

- the objective is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (3), and of M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 3.1.2, equation (3). These sections do not state the criterion, which follows from the divergence being infinite exactly when absolute continuity fails.
