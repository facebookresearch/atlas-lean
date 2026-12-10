# Stationary laws of bursty expression converge

This page considers the bursty gene-expression model with feedback. It asks how the stationary law of the concentration chain in a cell of size $V$ relates to the stationary law of its piecewise-deterministic limit as $V$ grows.

**Model.** In a cell of size $V$, protein copy number $N(t)$ is degraded at rate $r$ per molecule and produced in bursts: transcription events occur at rate $c(N/V)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst produces a geometric number $m \ge 0$ of proteins, $\mathbb{P}(m) = p_V^m q_V$, $p_V + q_V = 1$ (each short-lived mRNA is translated with probability $p_V$ before decaying), so jumps by $m \ge 1$ occur at rate $c(N/V)\,p_V^m q_V$ and a burst with $m = 0$ changes nothing. The concentration $X_V = N/V$ is then a *generalized density-dependent Markov chain* on $\{n/V\}$ with generator

$$\mathcal A_V f\big(\tfrac nV\big) = rn\Big[f\big(\tfrac{n-1}{V}\big) - f\big(\tfrac nV\big)\Big] + c\big(\tfrac nV\big)\sum_{m\ge1} p_V^m q_V \Big[f\big(\tfrac{n+m}{V}\big) - f\big(\tfrac nV\big)\Big].$$

Assume large bursts, $p_V/q_V = V/\lambda$ with $\lambda > 0$ fixed. The candidate limit is the piecewise-deterministic Markov process $X$ with generator

$$\mathcal A f(x) = -rx f'(x) + c(x)\int_0^\infty \big[f(x+y) - f(x)\big]\lambda e^{-\lambda y}\,dy:$$

deterministic exponential decay interrupted by exponentially distributed concentration jumps.

A stationary distribution of a process is a probability law that, taken as the initial law, remains the law of the process at every time $t \ge 0$. The symbol $\Rightarrow$ denotes weak convergence of probability laws as $V \to \infty$.

**Theorem.** Suppose $r > L_c/\lambda$ and $c(0) > 0$, and let $\pi_V$ and $\pi$ be the unique stationary distributions of $X_V$ and of $X$. Moreover $\pi_V \Rightarrow \pi$.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Theorem 4.5.
