# Finite-N law of one centered particle

This page concerns the long-time law of the position of one particle in a toy model of actin filament turnover with a fixed finite number $N$ of particles, where the position is measured from the center of mass and rescaled. It asks how this law is expressed through the joint laws of the inter-particle distances.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$. The distances are $D^n_{1j} = \bar X^n_1 - \bar X^n_j$, for $j = 2, \dots, N$.

**Notation.** For $1 \le k < N$, $\psi^k_N$ is the characteristic function, on $\mathbb{R}^k$, of the limit as $n \to \infty$ of the joint law of $(D^n_{12}, \dots, D^n_{1,k+1})$. So $\psi^{N-1}_N$ is the case $k = N-1$, which is the characteristic function of the limit joint law of all $N-1$ distances $(D^n_{12}, \dots, D^n_{1N})$. One centered particle is $\bar X^n_1$. Its stationary law is its limit law as $n \to \infty$, and $\phi_N$ is the characteristic function of this law, evaluated at a real number $s$.

**Theorem.** As $n \to \infty$ the law of $\bar X^n_1$ converges, and the stationary law of one centered particle has characteristic function $\phi_N(s) = \psi^{N-1}_N(s/N, \dots, s/N)$, $s \in \mathbb{R}$.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Corollary 5.2.
