# Large-N limit of the single-particle law

This page concerns the long-time law of the position of one particle in a toy model of actin filament turnover, where the position is measured from the center of mass and rescaled. It asks whether this single-particle law has a limit when the number $N$ of particles grows large.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$.

**Notation.** For each $N$, $\nu_N$ is the stationary law of one centered particle. This is the limit law on $\mathbb{R}$ of $\bar X^n_1$ as $n \to \infty$. The single-particle limit law $\nu_\infty$ is the weak limit of the laws $\nu_N$ as $N \to \infty$.

**Theorem.** As $N \to \infty$ the laws $\nu_N$ converge weakly, so the single-particle limit law $\nu_\infty$ exists.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Theorem 6.2.
