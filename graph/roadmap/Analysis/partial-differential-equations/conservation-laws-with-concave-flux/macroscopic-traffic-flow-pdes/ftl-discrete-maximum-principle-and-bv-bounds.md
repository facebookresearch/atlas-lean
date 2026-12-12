# Discrete maximum principle and total-variation bound for the Follow-the-Leader model

Solutions of the Follow-the-Leader system exist for all times without collisions and the discrete density never exceeds its initial maximum; for dyadic atomizations of a BV datum, the total variation of the discretised density never exceeds that of the datum.

Let $N$, $\ell$, $v$, $\bar{x}_0 < \dots < \bar{x}_N$ and $R$ be as in the Follow-the-Leader model. Then:

1. (**Discrete maximum principle.**) The Follow-the-Leader system has a unique solution defined for all $t \ge 0$, and for all $t \ge 0$ and $0 \le i \le N - 1$,

    $$
    \frac{\ell}{R} \le x_{i+1}(t) - x_i(t) \le \bar{x}_N - \bar{x}_0 + \bigl(v_{\max} - v(R)\bigr)\, t,
    $$

    so that $0 < y_i(t) \le R$.
2. (**Total-variation bound.**) Let $\bar{\rho} \in L^1(\mathbb{R}) \cap \mathrm{BV}(\mathbb{R})$ be nonnegative with compact support and $L = \int_{\mathbb{R}} \bar{\rho} > 0$, and let $[\bar{x}_{\min}, \bar{x}_{\max}]$ be the convex hull of its support. For $n \in \mathbb{N}$ set $N_n = 2^n$, $\ell_n = 2^{-n} L$, $\bar{x}^n_0 = \bar{x}_{\min}$ and $\bar{x}^n_i = \sup\{x \in \mathbb{R} : \int_{\bar{x}^n_{i-1}}^{x} \bar{\rho}(y)\, dy < \ell_n\}$ for $1 \le i \le N_n$. Let $\hat{\rho}^n$ be the discretised density of the Follow-the-Leader solution with $N = N_n$, $\ell = \ell_n$ and initial positions $\bar{x}^n_i$. Then for every $n \in \mathbb{N}$ and every $t \ge 0$,

    $$
    \mathrm{TV}\bigl(\hat{\rho}^n(t, \cdot)\bigr) \le \mathrm{TV}(\bar{\rho}),
    $$

    where the total variation is taken over $\mathbb{R}$ (so the jumps between $0$ and the end values at $x^n_0(t)$ and $x^n_{N_n}(t)$ count). The bound is the same for every $n$.

## Depends on

- [Follow-the-Leader microscopic traffic ODE model](follow-the-leader-microscopic-traffic-model.md)

## Proof depends on

- [Follow-the-Leader microscopic traffic ODE model](follow-the-leader-microscopic-traffic-model.md)

## Sources

- [M. Di Francesco and M. D. Rosini, Rigorous derivation of nonlinear scalar conservation laws from follow-the-leader type models via many particle limit, *Arch. Ration. Mech. Anal.* 217 (2015), 831–871](https://doi.org/10.1007/s00205-015-0843-4), Lemma 2.1, Section 2.4 (eqs. (2.15)–(2.19)) and Proposition 3.5 (numbering of arXiv:1404.7062v2).
