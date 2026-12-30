# Finite-N law of one inter-particle distance

This page concerns the long-time behaviour of the rescaled distance between two particles in a toy model of actin filament turnover by branching, for a fixed finite number $N$ of particles. It asks what the law of this distance is after many turnover steps.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$, and $\Delta$ denotes a random variable with this law. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}:$$

one filament disassembles and a new one branches off a randomly chosen parent at a random displacement. The cloud forms transient clusters but its center of mass wanders, so one studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$.

**Notation.** Let $D^n_{12} = \bar X^n_1 - \bar X^n_2$ be the distance between particles 1 and 2 at time $n$. Let $\xi$ be the characteristic function of $\Delta$ (its Fourier transform), and let $\lambda_N$ be the law of $\Delta/\sqrt N$. For each integer $k \ge 1$, $\lambda_N^{*k} = \lambda_N * \cdots * \lambda_N$ ($k$ factors) is the $k$-fold convolution of $\lambda_N$, which is the law of a sum of $k$ independent copies of $\Delta/\sqrt N$. The expression $\sum_{k\ge1}$ denotes the sum over all integers $k \ge 1$. In the statement, $\mu_N$ is the limit law of $D^n_{12}$ on $\mathbb{R}$, and $\psi_N$ is its characteristic function, evaluated at a real number $s$.

**Theorem.** As $n \to \infty$, $D^n_{12}$ converges in law to $\mu_N$ with characteristic function

$$\psi_N(s) = \frac{\xi(s/\sqrt N)}{N - 1 - (N-2)\,\xi(s/\sqrt N)}, \qquad s \in \mathbb{R},$$

and for $N > 2$, $\mu_N = \frac{1}{N-2}\sum_{k\ge1}\big(\frac{N-2}{N-1}\big)^k\lambda_N^{*k}$, a geometric mixture of convolution powers.

## Expansion

Look backward in time: two particles' positions share a common ancestor, and the distance between them is a sum of independent offsets along the two lineages back to the most recent common ancestor, as in a Moran genealogy. Each step merges the two lineages with probability of order $1/N$ and otherwise adds an offset to one of them with probability of order $1/N$, so the number of offsets separating them is geometric, giving the convolution-power mixture.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Theorem 3.1.
