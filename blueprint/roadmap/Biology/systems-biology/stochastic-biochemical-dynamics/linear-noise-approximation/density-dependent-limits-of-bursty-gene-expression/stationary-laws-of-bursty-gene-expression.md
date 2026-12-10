# Stationary laws of bursty gene expression

This page concerns the long-run behaviour of the bursty gene-expression model with feedback. It asks when the concentration chain and its piecewise-deterministic limit each have a unique stationary law, and what that law is.

**Model.** In a cell of size $V$, protein copy number $N(t)$ is degraded at rate $r$ per molecule and produced in bursts: transcription events occur at rate $c(N/V)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst produces a geometric number $m \ge 0$ of proteins, $\mathbb{P}(m) = p_V^m q_V$, $p_V + q_V = 1$ (each short-lived mRNA is translated with probability $p_V$ before decaying), so jumps by $m \ge 1$ occur at rate $c(N/V)\,p_V^m q_V$ and a burst with $m = 0$ changes nothing. The concentration $X_V = N/V$ is then a *generalized density-dependent Markov chain* on $\{n/V\}$ with generator

$$\mathcal A_V f\big(\tfrac nV\big) = rn\Big[f\big(\tfrac{n-1}{V}\big) - f\big(\tfrac nV\big)\Big] + c\big(\tfrac nV\big)\sum_{m\ge1} p_V^m q_V \Big[f\big(\tfrac{n+m}{V}\big) - f\big(\tfrac nV\big)\Big].$$

Assume large bursts, $p_V/q_V = V/\lambda$ with $\lambda > 0$ fixed. The candidate limit is the piecewise-deterministic Markov process $X$ with generator

$$\mathcal A f(x) = -rx f'(x) + c(x)\int_0^\infty \big[f(x+y) - f(x)\big]\lambda e^{-\lambda y}\,dy:$$

deterministic exponential decay interrupted by exponentially distributed concentration jumps.

A stationary distribution of a process is a probability law that, taken as the initial law, remains the law of the process at every time $t \ge 0$. A stationary density is the density of such a law. Here $\pi_V$ denotes the stationary distribution of $X_V$, a probability law on the lattice $\{n/V : n \ge 0\}$ written as a function $\pi_V(n/V)$ of the lattice point, and $p$ denotes the stationary density of $X$ on $x > 0$. The normalizing constants $A_V > 0$ and $A > 0$ are the positive numbers that make $\sum_{n \ge 0} \pi_V(n/V) = 1$ and $\int_0^\infty p(x)\,dx = 1$, respectively.

**Theorem.** If $r > L_c/\lambda$ and $c(0) > 0$, then $X_V$ has the unique stationary distribution $\pi_V\big(\tfrac nV\big) = A_V\,\frac{p_V^n}{n!}\prod_{k=0}^{n-1}\Big(\frac{c(k/V)}{r} + k\Big)$, $n \ge 0$, and $X$ has the unique stationary density $p(x) = A\,x^{-1}\exp\!\big(-\lambda x + \frac1r\int_1^x \frac{c(y)}{y}dy\big)$, $x > 0$, with normalizing constants $A_V, A$.

## Expansion

The one-dimensional chain is a birth-and-death-with-jumps chain whose stationary equation telescopes into a product formula; the PDMP density solves the stationary forward equation, a first-order integro-differential equation whose solution under exponential jumps reduces to the stated integral exponent.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Theorem 4.2.
