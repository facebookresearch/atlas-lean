# Finite-N joint law of inter-particle distances

This page concerns the joint long-time behaviour of several rescaled distances from one particle to others in a toy model of actin filament turnover, for a fixed finite number $N$ of particles. It asks whether the joint laws of these distances settle down, and how their characteristic functions are described.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$. The distances are $D^n_{1j} = \bar X^n_1 - \bar X^n_j$, for $j = 2, \dots, N$.

**Notation.** Fix an integer $k$ with $1 \le k < N$. $(D_{12}, \dots, D_{1,k+1})$ denotes the vector of the first $k$ distances at time $n$, with the time index left out. So $D_{12} = D^n_{12} = \bar X^n_1 - \bar X^n_2$, and so on up to $D_{1,k+1} = D^n_{1,k+1} = \bar X^n_1 - \bar X^n_{k+1}$. $\psi^k_N$ is the characteristic function of the limit as $n \to \infty$ of the joint law of this vector, which is a function of $(s_1, \dots, s_k) \in \mathbb{R}^k$. A recursion in $k$ is a formula that gives $\psi^k_N$ in terms of $\psi^{k-1}_N$, $N$ and the law of the offsets.

**Theorem.** For each $1 \le k < N$ the joint law of $(D_{12}, \dots, D_{1,k+1})$ converges as $n \to \infty$, with characteristic functions $\psi^k_N$ given by an explicit recursion in $k$.

## Expansion

Look backward in time: the positions share common ancestors, and their distances are sums of independent offsets along the lineages, as in a Moran genealogy. The recursion for joint distances is the same coalescent bookkeeping for $k+1$ lineages.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Theorem 5.1.
