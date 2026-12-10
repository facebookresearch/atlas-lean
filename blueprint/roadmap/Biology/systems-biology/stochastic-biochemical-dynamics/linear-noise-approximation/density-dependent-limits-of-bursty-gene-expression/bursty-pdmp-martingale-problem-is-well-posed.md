# Bursty PDMP martingale problem is well posed

This page concerns the piecewise-deterministic process that describes bursty protein production with feedback at the level of concentrations. It asks whether this process is the only one its generator determines, and whether it can make infinitely many jumps in finite time.

**Model.** Protein concentration decays at rate $r > 0$ and increases in bursts. At concentration $x$, bursts occur at rate $c(x)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst adds an exponentially distributed amount with rate $\lambda > 0$. The piecewise-deterministic Markov process $X$ has generator

$$\mathcal A f(x) = -rx f'(x) + c(x)\int_0^\infty \big[f(x+y) - f(x)\big]\lambda e^{-\lambda y}\,dy:$$

deterministic exponential decay interrupted by exponentially distributed concentration jumps. Between its jump times $T_1 < T_2 < \cdots$, the process follows $\dot x = -rx$; it jumps at rate $c$ evaluated along this path, and each jump adds an independent $\mathrm{Exp}(\lambda)$ amount.

$X$ is *nonexplosive* when $T_n \to \infty$ almost surely, so that it makes finitely many jumps in every bounded time interval and never reaches the tomb state $\infty$ in finite time. Let $\nu$ be a probability law on $\mathbb{R}_+$, and let $D(\mathbb{R}_+, \mathbb{R}_+)$ be the space of right-continuous paths with left limits from $[0,\infty)$ to $\mathbb{R}_+$. A process $Y$ with paths in $D(\mathbb{R}_+, \mathbb{R}_+)$ *solves the martingale problem for* $(\mathcal A, \nu)$ when $Y(0)$ has law $\nu$ and $f(Y(t)) - f(Y(0)) - \int_0^t \mathcal A f(Y(s))\,ds$ is a martingale for every continuously differentiable $f$ with compact support in $\mathbb{R}_+$. The solution is *unique* when every solution has the same law.

**Theorem.** For every probability law $\nu$ on $\mathbb{R}_+$, the process $X$ with $X(0)$ of law $\nu$ is the unique nonexplosive solution of the martingale problem for $(\mathcal A, \nu)$.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Section 3, the theorem characterizing the PDMP by its martingale problem and its nonexplosiveness, applied with $F(x) = -rx$ and $\mu(dy) = \lambda e^{-\lambda y}dy$ as in Section 4.
