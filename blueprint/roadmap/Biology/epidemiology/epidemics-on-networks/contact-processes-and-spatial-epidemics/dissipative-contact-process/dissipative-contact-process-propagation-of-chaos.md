# Dissipative contact process: propagation of chaos

This page concerns the mean-field dissipative contact process with fixed parameters. It asks how the infected fraction and the mean infectivity of $N$ individuals behave as $N$ grows, and which deterministic system describes them in the limit.

**Model.** Each of $N$ individuals has an infectivity level $x_i(t) \in [0, 1]$, with $x_i = 0$ meaning healthy. A healthy individual becomes infected, jumping to $x_i = 1$, at rate $\lambda v_N(t)$, where $v_N = \frac1N\sum_j x_j$ is the mean infectivity; while infected, its infectivity decays deterministically, $\dot x_i = -\alpha x_i$ (dissipation); and it recovers, jumping to $0$, at rate $r$. Here $\lambda, \alpha, r > 0$ are fixed constants. Let $m_N = \frac1N\#\{i : x_i > 0\}$ be the infected fraction.

**Notation.** $\mu_0$ is a probability distribution on $[0,1]$. It is the common law of the initial infectivity levels $x_i(0)$, and also the law of the initial state $\bar x(0)$ of the nonlinear process $\bar x$ below.

**Theorem.** Let the $x_i(0)$ be i.i.d. with law $\mu_0$, and let $\bar x$ be the nonlinear process with the same dynamics except that the infection rate $\lambda v_N(t)$ is replaced by $\lambda v(t)$, $v(t) = \mathbb E[\bar x(t)]$. Then $m(t) = \mathbb P[\bar x(t) > 0]$ and $v(t)$ solve the mean-field ODE

$$\dot m = \lambda(1-m)v - rm, \qquad \dot v = \lambda(1-m)v - (r+\alpha)v,$$

and for every $T > 0$ there is a constant $B_T$ (depending only on $\lambda, \alpha, r, T$) with $\mathbb E\big[\sup_{t\le T}|m_N(t) - m(t)|\big] \le B_T/\sqrt N$ and $\mathbb E\big[\sup_{t\le T}|v_N(t) - v(t)|\big] \le B_T/\sqrt N$.

## Sources

- Paolo Dai Pra and Elisa Marini, "Noise-induced oscillations for the mean-field dissipative contact process", Electronic Journal of Probability 30 (2025), 1–31, <https://doi.org/10.1214/25-ejp1358>; numbering as in arXiv:2403.03783: Corollary 2.2, which follows from Theorem 2.1, with the mean-field ODE for $m$ and $v$ derived right after it.
