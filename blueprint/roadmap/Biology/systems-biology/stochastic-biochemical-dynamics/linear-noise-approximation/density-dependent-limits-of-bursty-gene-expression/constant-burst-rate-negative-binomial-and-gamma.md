# Constant burst rate: negative binomial and Gamma

This page treats the unregulated case of the bursty gene-expression model, where transcription occurs at a constant rate. It identifies in closed form the stationary laws of the concentration chain and of its piecewise-deterministic limit.

**Model.** In a cell of size $V$, protein copy number $N(t)$ is degraded at rate $r$ per molecule and produced in bursts: transcription events occur at rate $c(N/V)$, where $c : \mathbb{R}_+ \to \mathbb{R}_+$ is Lipschitz with constant $L_c$ (encoding feedback regulation), and each burst produces a geometric number $m \ge 0$ of proteins, $\mathbb{P}(m) = p_V^m q_V$, $p_V + q_V = 1$ (each short-lived mRNA is translated with probability $p_V$ before decaying), so jumps by $m \ge 1$ occur at rate $c(N/V)\,p_V^m q_V$ and a burst with $m = 0$ changes nothing. The concentration $X_V = N/V$ is then a *generalized density-dependent Markov chain* on $\{n/V\}$ with generator

$$\mathcal A_V f\big(\tfrac nV\big) = rn\Big[f\big(\tfrac{n-1}{V}\big) - f\big(\tfrac nV\big)\Big] + c\big(\tfrac nV\big)\sum_{m\ge1} p_V^m q_V \Big[f\big(\tfrac{n+m}{V}\big) - f\big(\tfrac nV\big)\Big].$$

Assume large bursts, $p_V/q_V = V/\lambda$ with $\lambda > 0$ fixed. The candidate limit is the piecewise-deterministic Markov process $X$ with generator

$$\mathcal A f(x) = -rx f'(x) + c(x)\int_0^\infty \big[f(x+y) - f(x)\big]\lambda e^{-\lambda y}\,dy:$$

deterministic exponential decay interrupted by exponentially distributed concentration jumps.

A stationary distribution of a process is a probability law that, taken as the initial law, remains the law of the process at every time $t \ge 0$. Here $\pi_V$ is the unique stationary distribution of $X_V$ on $\{n/V : n \ge 0\}$, and $p$ is the density of the unique stationary distribution of $X$ on $x > 0$. The Pochhammer symbol is $(a)_n = a(a+1)\cdots(a+n-1)$, with $(a)_0 = 1$, and $\Gamma$ is the Gamma function.

**Theorem.** If $c \equiv c > 0$, $\pi_V$ is negative binomial, $\pi_V(n/V) = \frac{(c/r)_n}{n!}p_V^n(1-p_V)^{c/r}$, and $p$ is the Gamma density $\frac{\lambda^{c/r}}{\Gamma(c/r)}x^{c/r-1}e^{-\lambda x}$, for $n \ge 0$ and $x > 0$.

## Expansion

The Gamma limit is the Friedman–Cai–Xie protein distribution.

The source's Corollary 4.4 prints $\frac{1}{\Gamma(c/r)}x^{c/r-1}e^{-\lambda x}$, which integrates to $\lambda^{-c/r}$; the factor $\lambda^{c/r}$ is needed for normalization. This page therefore corrects a misprint in Corollary 4.4. The correction follows from the source's Theorem 4.2, of which the corollary is the special case $c \equiv c$. A constant $c$ has Lipschitz constant $L_c = 0$, so the hypothesis $r > L_c/\lambda$ of Theorem 4.2 holds. Its stationary density becomes $p(x) = A\,x^{-1}\exp\!\big(-\lambda x + \frac{c}{r}\ln x\big) = A\,x^{c/r-1}e^{-\lambda x}$. Since $\int_0^\infty x^{c/r-1}e^{-\lambda x}\,dx = \Gamma(c/r)\,\lambda^{-c/r}$, the normalizing constant must be $A = \lambda^{c/r}/\Gamma(c/r)$. In the same way, Theorem 4.2's product becomes $\prod_{k=0}^{n-1}(c/r + k) = (c/r)_n$, and normalization gives $A_V = (1-p_V)^{c/r}$, which agrees with the negative binomial law printed in Corollary 4.4.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Corollary 4.4; the normalizing factor $\lambda^{c/r}$ follows from Theorem 4.2.
