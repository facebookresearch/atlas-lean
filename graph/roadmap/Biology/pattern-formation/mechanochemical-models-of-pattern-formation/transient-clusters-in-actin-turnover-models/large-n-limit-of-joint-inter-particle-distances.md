# Large-N limit of joint inter-particle distances

This page concerns the joint long-time laws of several rescaled distances from one particle to others in a toy model of actin filament turnover, in the limit of a large number $N$ of particles. It asks whether the joint characteristic functions have limits, and which equations tie these limits together.

**Setting.** A toy model of actin filament turnover by branching uses $N \ge 2$ point particles on $\mathbb{R}$ (projected filament centers). Their positions are $X^n_k$, for $k = 1, \dots, N$, at times $n = 0, 1, 2, \dots$. At each time step $n+1$ an ordered pair of distinct indices $(i_{n+1}, j_{n+1})$ is chosen uniformly, independently of the past. An independent offset $\Delta_{n+1}$ is drawn from a fixed symmetric centered law with variance $\sigma^2 > 0$. Then

$$X^{n+1}_k = X^n_k \ (k \ne i_{n+1}), \qquad X^{n+1}_{i_{n+1}} = X^n_{j_{n+1}} + \Delta_{n+1}.$$

One studies positions relative to the mean position $\langle X^n\rangle$ (the average of $X^n_1, \dots, X^n_N$), rescaled by $\sqrt N$: $\bar X^n_k = (X^n_k - \langle X^n\rangle)/\sqrt N$. The distances are $D^n_{1j} = \bar X^n_1 - \bar X^n_j$, for $j = 2, \dots, N$.

**Notation.** For $1 \le k < N$, $\psi^k_N$ is the characteristic function of the limit as $n \to \infty$ of the joint law of $(D^n_{12}, \dots, D^n_{1,k+1})$. It is a function of $(s_1, \dots, s_k) \in \mathbb{R}^k$. For fixed $k$, $\psi^k_\infty$ is the pointwise limit of $\psi^k_N$ as $N \to \infty$, and $\psi^{k-1}_\infty$ is the same object for $k-1$. In the formula, $\sum_i$ is the sum over $i = 1, \dots, k$. $\sum_{i\ne j}$ is the sum over ordered pairs of distinct indices $i, j \in \{1, \dots, k\}$. $(\ldots\hat s_i\ldots)$ is the $(k-1)$-tuple made from $(s_1, \dots, s_k)$ by removing the $i$-th entry. $(\ldots\hat s_i, s_j + s_i\ldots)$ is the same tuple with, in addition, the entry $s_j$ replaced by $s_j + s_i$.

**Theorem.** As $N \to \infty$ the joint limits $\psi^k_\infty$ exist and satisfy, for $k \ge 2$,

$$\psi^k_\infty(s_1,\dots,s_k) = \frac{2\sum_i \psi^{k-1}_\infty(\ldots\hat s_i\ldots) + \sum_{i\ne j}\psi^{k-1}_\infty(\ldots\hat s_i, s_j + s_i\ldots)}{k(k+1) + \frac{\sigma^2}{2}\big(s_1^2 + \cdots + s_k^2 + (s_1 + \cdots + s_k)^2\big)},$$

with $\psi^1_\infty(s) = 2/(2 + \sigma^2 s^2)$ for $s \in \mathbb{R}$.

## Expansion

The recursion for joint distances is the same coalescent bookkeeping for $k+1$ lineages as in a Moran genealogy, which is why the limit resembles a Fleming–Viot superprocess seen from its center.

## Sources

- Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>; numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Theorem 6.1.
