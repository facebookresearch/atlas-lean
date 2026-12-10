# Bursty chain martingale problem is well posed

This page concerns the Markov chain that models bursty protein production with feedback in a cell of fixed size, read as a concentration. It asks whether the chain is the only process its generator determines, and whether it can make infinitely many jumps in finite time.

**Model.** In a cell of size $V$, protein copy number $N(t)$ is degraded at rate $r$ per molecule and produced in bursts: transcription events occur at rate $c(N/V)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst produces a geometric number $m \ge 0$ of proteins, $\mathbb{P}(m) = p_V^m q_V$, $p_V + q_V = 1$ (each short-lived mRNA is translated with probability $p_V$ before decaying), so jumps by $m \ge 1$ occur at rate $c(N/V)\,p_V^m q_V$ and a burst with $m = 0$ changes nothing. The concentration $X_V = N/V$ is then a *generalized density-dependent Markov chain* on $E_V = \{n/V : n = 0, 1, 2, \dots\}$ with generator

$$\mathcal A_V f\big(\tfrac nV\big) = rn\Big[f\big(\tfrac{n-1}{V}\big) - f\big(\tfrac nV\big)\Big] + c\big(\tfrac nV\big)\sum_{m\ge1} p_V^m q_V \Big[f\big(\tfrac{n+m}{V}\big) - f\big(\tfrac nV\big)\Big].$$

$X_V$ is *nonexplosive* when, almost surely, it makes finitely many jumps in every bounded time interval. Let $\nu_V$ be a probability law on $E_V$. A process $Y$ on $E_V$ with right-continuous paths that have left limits *solves the martingale problem for* $(\mathcal A_V, \nu_V)$ when $Y(0)$ has law $\nu_V$ and $f(Y(t)) - f(Y(0)) - \int_0^t \mathcal A_V f(Y(s))\,ds$ is a martingale for every function $f$ on $E_V$ that vanishes outside a finite set. The solution is *unique* when every solution has the same law.

**Theorem.** For every $V > 0$ and every probability law $\nu_V$ on $E_V$, the chain $X_V$ with $X_V(0)$ of law $\nu_V$ is the unique nonexplosive solution of the martingale problem for $(\mathcal A_V, \nu_V)$.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: the theorem on well-posedness of the martingale problem for the generalized density-dependent Markov chain, applied to the single-cell chain of Section 4.
