# Normal-mixture distance law for Gaussian offsets

This page concerns the long-time law of the rescaled distance between two particles in a toy model of actin filament turnover, for a finite number $N > 2$ of particles. It treats the special case where the random branching offsets have a normal law, and asks what explicit form the distance law then takes.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$, and $\Delta$ denotes a random variable with this law. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$.

**Notation.** Let $D^n_{12} = \bar X^n_1 - \bar X^n_2$ be the distance between particles 1 and 2 at time $n$, and let $\mu_N$ be its limit law on $\mathbb{R}$ as $n \to \infty$. Let $\lambda_N$ be the law of $\Delta/\sqrt N$. For each integer $k \ge 1$, $\lambda_N^{*k} = \lambda_N * \cdots * \lambda_N$ ($k$ factors) is the $k$-fold convolution of $\lambda_N$, which is the law of a sum of $k$ independent copies of $\Delta/\sqrt N$. The expression $\sum_{k\ge1}$ denotes the sum over all integers $k \ge 1$. $\mathcal N(m, v)$ denotes the normal law with mean $m$ and variance $v$, and offsets are Gaussian when $\Delta$ has law $\mathcal N(0, \sigma^2)$.

**Theorem.** Let $N > 2$. The limit law of $D^n_{12}$ is the geometric mixture $\mu_N = \frac{1}{N-2}\sum_{k\ge1}\big(\frac{N-2}{N-1}\big)^k\lambda_N^{*k}$. For Gaussian offsets this is an explicit mixture of centered normals with variances $k\sigma^2/N$, because each $\lambda_N^{*k}$ is then $\mathcal N(0, k\sigma^2/N)$.

## Expansion

Backward in time, each step merges the two lineages with probability of order $1/N$ and otherwise adds an offset to one of them with probability of order $1/N$, so the number of offsets separating them is geometric, giving the convolution-power mixture.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Theorem 3.1 and Corollary 3.2.
