# Imbert–Monneau flux-limited viscosity solutions and comparison principle on junctions

For continuous, quasi-convex and coercive Hamiltonians on a junction, every monotone junction condition acts on continuous solutions as a flux-limited condition with a single limiter $A$, and flux-limited problems satisfy a comparison principle and have a unique solution within distance $C_T$ of the initial datum.

Let $J = \bigcup_{i=1}^N J_i$ be a junction of $N \ge 1$ half-lines $J_i \cong [0, \infty)$ glued at the junction point $0$, with geodesic distance $d$. For each $i$ let $H_i : \mathbb{R} \to \mathbb{R}$ be continuous, quasi-convex and coercive, and let $p_i^0 \in \mathbb{R}$ be such that $H_i$ is nonincreasing on $(-\infty, p_i^0]$ and nondecreasing on $[p_i^0, \infty)$. Let $H_i^-(q) = H_i(\min(q, p_i^0))$ be its nonincreasing part and $A_0 = \max_{1 \le i \le N} \min_{\mathbb{R}} H_i$. For a **flux limiter** $A \ge A_0$, the junction function is

$$
F_A(p_1, \dots, p_N) = \max\Bigl(A,\; \max_{1 \le i \le N} H_i^-(p_i)\Bigr).
$$

For $T > 0$ and $u_0 : J \to \mathbb{R}$, a function $u : [0, T) \times J \to \mathbb{R}$ is an **$A$-flux-limited sub-solution** (respectively super-solution) of $u_t + H_i(u_x) = 0$ on $(0, T) \times (J_i \setminus \{0\})$, $u_t + F_A(u_x) = 0$ at $x = 0$, with $u(0, \cdot) = u_0$, if for every $C^1$ test function $\varphi$ touching the upper semicontinuous envelope $u^*$ from above (respectively the lower semicontinuous envelope $u_*$ from below) at $(t_0, x_0)$ with $t_0 \in (0, T)$, one has $\varphi_t + H_i(\varphi_x) \le 0$ (respectively $\ge 0$) if $x_0 \in J_i \setminus \{0\}$ and $\varphi_t + F_A(\varphi_x) \le 0$ (respectively $\ge 0$) if $x_0 = 0$, and $u^*(0, \cdot) \le u_0$ (respectively $u_*(0, \cdot) \ge u_0$) on $J$. A **relaxed** sub- or super-solution for a junction function $F$ is defined in the same way, except that at $x_0 = 0$ either the inequality for $F$ or the inequality for some $H_i$ with $\partial_i \varphi$ is required. Then:

1. (**Reduction to flux-limited conditions.**) If $F : \mathbb{R}^N \to \mathbb{R}$ is continuous and nonincreasing in each variable, there is $A_F \in \mathbb{R}$ such that every continuous relaxed solution of $u_t + H_i(u_x) = 0$, $u_t + F(u_x) = 0$ at $x = 0$, is an $A_F$-flux-limited solution.
2. (**Comparison.**) Let $u_0$ be uniformly continuous. If $u$ is a relaxed sub-solution and $v$ a relaxed super-solution of the $A$-flux-limited problem with $u(t, x) \le C_T(1 + d(0, x))$ and $v(t, x) \ge -C_T(1 + d(0, x))$ on $[0, T) \times J$ for some $C_T > 0$, then $u \le v$ on $[0, T) \times J$.
3. (**Existence and uniqueness.**) For uniformly continuous $u_0$ there is a unique continuous relaxed solution $u$ of the $A$-flux-limited problem such that for every $T > 0$ there is $C_T > 0$ with $|u(t, x) - u_0(x)| \le C_T$ on $[0, T) \times J$.

## Depends on

- [Viscosity solution of a first-order equation](../../viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Proof depends on

- [Comparison principle for first-order equations](../../viscosity-solutions-of-hamilton-jacobi-equations/comparison-principle-structure-conditions.md)

## Sources

- [C. Imbert and R. Monneau, Flux-limited solutions for quasi-convex Hamilton–Jacobi equations on networks, *Ann. Sci. Éc. Norm. Supér.* (4) 50 (2017), 357–448](https://doi.org/10.24033/asens.2323), Section 1 (eqs. (1.1)–(1.10), Theorems 1.1, 1.5 and 1.6) and Definitions 2.1–2.2 (numbering of arXiv:1306.2428v6, 2017).
