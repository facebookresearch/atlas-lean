# Bursty gene expression chain converges to a PDMP

This page concerns a stochastic model of bursty protein production under feedback regulation. It asks what the copy-number Markov chain, read as a concentration, becomes as the cell size $V$ grows while burst sizes grow in proportion.

**Model.** In a cell of size $V$, protein copy number $N(t)$ is degraded at rate $r$ per molecule and produced in bursts: transcription events occur at rate $c(N/V)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst produces a geometric number $m \ge 0$ of proteins, $\mathbb{P}(m) = p_V^m q_V$, $p_V + q_V = 1$ (each short-lived mRNA is translated with probability $p_V$ before decaying), so jumps by $m \ge 1$ occur at rate $c(N/V)\,p_V^m q_V$ and a burst with $m = 0$ changes nothing. The concentration $X_V = N/V$ is then a *generalized density-dependent Markov chain* on $\{n/V\}$ with generator

$$\mathcal A_V f\big(\tfrac nV\big) = rn\Big[f\big(\tfrac{n-1}{V}\big) - f\big(\tfrac nV\big)\Big] + c\big(\tfrac nV\big)\sum_{m\ge1} p_V^m q_V \Big[f\big(\tfrac{n+m}{V}\big) - f\big(\tfrac nV\big)\Big].$$

Assume large bursts, $p_V/q_V = V/\lambda$ with $\lambda > 0$ fixed. The candidate limit is the piecewise-deterministic Markov process $X$ with generator

$$\mathcal A f(x) = -rx f'(x) + c(x)\int_0^\infty \big[f(x+y) - f(x)\big]\lambda e^{-\lambda y}\,dy:$$

deterministic exponential decay interrupted by exponentially distributed concentration jumps.

Here $D(\mathbb{R}_+, \mathbb{R}_+)$ is the space of right-continuous paths with left limits from $[0,\infty)$ to $\mathbb{R}_+$, with the Skorokhod topology. The symbol $\Rightarrow$ denotes weak convergence (convergence in distribution).

**Theorem.** If $X_V(0) \Rightarrow X(0)$, then $X_V \Rightarrow X$ in $D(\mathbb{R}_+, \mathbb{R}_+)$ as $V \to \infty$.

## Expansion

With burst sizes of order $V$, a geometric number of copies with mean $V/\lambda$ becomes, after division by $V$, an $\mathrm{Exp}(\lambda)$ jump in concentration, while unit-step degradation becomes the drift $-rx$; generator convergence on a core plus well-posedness gives weak convergence.

The source proves the functional limit more generally, for multi-gene networks whose regulated burst-size laws, rescaled by $V$, converge to limiting jump kernels under its conditions (4); that generalization is not part of this statement.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Theorem 4.1.
