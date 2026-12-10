# Closed form of the stochastic interaction

This page concerns the stochastic interaction, the integrated-information measure obtained by projecting the joint law of two consecutive states of a system onto the fully split model, and asks for its value in terms of conditional entropies.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces and a strictly positive joint law $\tilde P$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). An integrated-information measure is the Kullback-Leibler distance from $\tilde P$ to a **split model** $\mathcal M$ in which causal cross-connections $X_j \to Y_i$ ($j \ne i$) are removed,
$$
\Phi_{\mathcal M}(\tilde P) = \inf_{Q \in \mathcal M} D_Z(\tilde P \,\|\, Q),
$$
where $D_Z(P \,\|\, Q) = \sum_z P(z) \log \frac{P(z)}{Q(z)}$ is the Kullback-Leibler divergence of laws on $Z$.

**Stochastic interaction.** The split model is $\mathcal M_{SI} = \{Q : Q(Y \mid X) = \bigotimes_i Q(Y_i \mid X_i)\}$, the laws whose conditional law of $Y$ given $X$ is the product over units of the single-unit conditionals $Q(Y_i \mid X_i)$, and $\Phi_{SI} = \Phi_{\mathcal M_{SI}}(\tilde P)$. Here $H(Y \mid X) = -\sum_{x, y} \tilde P(x, y) \log \tilde P(y \mid x)$ is the conditional entropy of $Y$ given $X$ under $\tilde P$, and $H(Y_i \mid X_i) = -\sum_{x_i, y_i} \tilde P(x_i, y_i) \log \tilde P(y_i \mid x_i)$ is the conditional entropy of $Y_i$ given $X_i$.

**Proposition.** For every strictly positive $\tilde P$ on $Z$,
$$
\Phi_{SI} = \sum_{i=1}^n H(Y_i \mid X_i) - H(Y \mid X).
$$

## Expansion

For $\mathcal M_{SI}$ the minimizer keeps $\tilde P(x)$ and replaces the transition kernel by the product of its single-unit marginals, so the divergence is the multi-information of the conditional, $\sum_i H(Y_i \mid X_i) - H(Y \mid X)$.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 1.1, subsection on Stochastic Interaction, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
