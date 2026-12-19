# Abstract additive Schwarz condition-number bound for domain decomposition

In the abstract Schwarz theory of overlapping domain decomposition, a stable coarse-plus-local subspace decomposition with bounded local overlap yields a preconditioned operator whose spectral condition number is bounded independently of the fine mesh size (and subdomain count when relative overlap $\delta / H$ is bounded below).

Let $V$ be a finite-dimensional space with SPD bilinear form $a(\cdot, \cdot)$ and exact or inexact local solvers given by symmetric positive-definite bilinear forms $\tilde{a}_i(\cdot, \cdot)$ on subspaces $V_0, V_1, \dots, V_N \subseteq V$ (where $V_0$ is a coarse space and $V_1, \dots, V_N$ are local overlapping subdomain spaces), defining the additive Schwarz operator $T_{\mathrm{AS}} = \sum_{i=0}^N T_i$ via $\tilde{a}_i(T_i u, v_i) = a(u, v_i)$ for $v_i \in V_i$. Assume:

1. (**Stable decomposition**) every $u \in V$ decomposes as $u = \sum_{i=0}^N u_i$ ($u_i \in V_i$) with $\sum_{i=0}^N \tilde{a}_i(u_i, u_i) \le C_0^2 \, a(u, u)$;
2. (**Strengthened Cauchy–Schwarz**) there exist constants $\varepsilon_{ij} \in [0, 1]$ for $1 \le i, j \le N$ such that $|a(u_i, u_j)| \le \varepsilon_{ij} a(u_i, u_i)^{1/2} a(u_j, u_j)^{1/2}$ for all $u_i \in V_i, u_j \in V_j$, and the symmetric matrix $\mathcal{E} = (\varepsilon_{ij})_{1 \le i,j \le N}$ has spectral radius $\rho(\mathcal{E})$;
3. (**Local stability**) $a(u_i, u_i) \le \omega \, \tilde{a}_i(u_i, u_i)$ for all $u_i \in V_i$ ($0 \le i \le N$).

Then $T_{\mathrm{AS}}$ is $a$-self-adjoint and positive definite, and its spectral condition number satisfies

$$
\kappa_a(T_{\mathrm{AS}}) = \frac{\lambda_{\max}(T_{\mathrm{AS}})}{\lambda_{\min}(T_{\mathrm{AS}})} \le C_0^2 \, \omega \bigl(\rho(\mathcal{E}) + 1\bigr).
$$

For two-level overlapping Schwarz for piecewise-linear finite elements on a quasi-uniform mesh of size $h$, with a coarse space of piecewise-linear functions on a shape-regular coarse mesh of size $H$, subdomains of diameter $H$ extended by overlap width $\delta$, each point in a bounded number of subdomains, and exact local and coarse solvers ($\omega = 1$), one obtains $C_0^2 \le C (1 + H / \delta)$, giving $\kappa_a(T_{\mathrm{AS}}) \le C (1 + H / \delta)$ — independent of both $h$ and $N$ whenever $\delta / H$ is bounded below.

## Depends on

- [Spectral equivalence of SPD operators and preconditioned condition number](spectral-equivalence-and-preconditioned-condition-number.md)

## Proof depends on

- [Spectral equivalence of SPD operators and preconditioned condition number](spectral-equivalence-and-preconditioned-condition-number.md)

## Expansion

A complete decomposition requires separate pages for: (1) Lions's lemma establishing the lower spectral bound $a(T_{\mathrm{AS}} u, u) \ge C_0^{-2} a(u, u)$ from the stable decomposition; (2) the upper spectral bound $a(T_{\mathrm{AS}} u, u) \le \omega (\rho(\mathcal{E}) + 1) a(u, u)$ via the strengthened Cauchy–Schwarz matrix $\mathcal{E}$; and (3) geometric verification of the stable decomposition with $C_0^2 = O(1 + H / \delta)$ for overlapping finite-element subdomains using a coarse quasi-interpolant and subdomain partition of unity.

## Sources

- [A. Toselli and O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer, 2005](https://doi.org/10.1007/b137868), Chapter 2, Theorem 2.7, p. 43, and Chapter 3, Theorem 3.13, pp. 71–74.
