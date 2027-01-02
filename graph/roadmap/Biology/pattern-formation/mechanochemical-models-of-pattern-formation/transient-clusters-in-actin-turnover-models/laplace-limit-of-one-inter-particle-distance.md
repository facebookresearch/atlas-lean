# Laplace limit of one inter-particle distance

This page concerns the rescaled distance between two particles in a toy model of actin filament turnover, after many turnover steps, when the number $N$ of particles grows large. It asks what law the long-time distance law approaches, and how that law depends on the law of the branching offsets.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$.

**Notation.** Let $D^n_{12} = \bar X^n_1 - \bar X^n_2$ be the distance between particles 1 and 2 at time $n$. For each $N$, let $\mu_N$ be the limit law of $D^n_{12}$ on $\mathbb{R}$ as $n \to \infty$. Here $\lim_{N\to\infty}\mu_N$ denotes the weak limit of the laws $\mu_N$ as the population size $N$ tends to infinity, which is the pointwise limit of their characteristic functions. In the statement, $s$ is the real argument of the characteristic function and $y$ is the real argument of the density.

**Theorem.** The limit $\mu_\infty = \lim_{N\to\infty}\mu_N$ is the Laplace law with mean $0$ and variance $\sigma^2$: characteristic function $\frac{2}{2 + \sigma^2 s^2}$, density $\frac{1}{\sqrt2\,\sigma}e^{-\sqrt2|y|/\sigma}$, whatever the offset law.

## Expansion

Backward in time, the distance between two particles is a sum of a geometric number of independent offsets along their two lineages back to the most recent common ancestor. With offsets scaled by $1/\sqrt N$, the geometric sum of many small steps converges to a Laplace law (a Brownian motion evaluated at an exponential time).

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Corollary 3.3.
