# Local exact boundary controllability of 1D quasilinear hyperbolic systems

A 1D quasilinear strictly hyperbolic system on $[0, L]$ with non-zero characteristic speeds is locally exactly boundary controllable in $C^1([0, L])$ in any time exceeding the maximal characteristic crossing time.

Let $L > 0$, $n = m + p \ge 1$, and consider the 1D quasilinear strictly hyperbolic system $\partial_t y + A(y)\, \partial_x y = S(y)$ on $(0, L) \times (0, T)$ with $A, S \in C^2$, $S(0) = 0$, and non-zero eigenvalues at the origin $\lambda_1(0) < \dots < \lambda_p(0) < 0 < \lambda_{p+1}(0) < \dots < \lambda_n(0)$. Define the **two-sided minimal controllability time**

$$
T_0 = L \max\!\left( \frac{1}{|\lambda_p(0)|},\; \frac{1}{\lambda_{p+1}(0)} \right),
$$

and the **one-sided minimal controllability time** (when controls act only at $x = L$, with $p \ge m$ and nonsingular reflection at $x = 0$) $T_1 = L\bigl(|\lambda_p(0)|^{-1} + \lambda_{p+1}(0)^{-1}\bigr)$.

**Theorem (Li–Rao 2003).** For every $T > T_0$ (with controls on all $m$ incoming modes at $x = 0$ and all $p$ incoming modes at $x = L$), there exists $\varepsilon > 0$ such that for any initial state $y_0 \in C^1([0, L]; \mathbb{R}^n)$ and target state $y_T \in C^1([0, L]; \mathbb{R}^n)$ with $\|y_0\|_{C^1} \le \varepsilon$ and $\|y_T\|_{C^1} \le \varepsilon$, there exist $C^1$ boundary controls driving the system from $y(\cdot, 0) = y_0$ to the exact terminal state $y(\cdot, T) = y_T$. The constructive proof exchanges the roles of space $x$ and time $t$ to solve semi-global $C^1$ sideways Cauchy problems on characteristic triangles covering $[0, L] \times [0, T]$.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)

## Proof depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)

## Sources

- [T.-T. Li and B.-P. Rao, Exact boundary controllability for quasi-linear hyperbolic systems, *SIAM J. Control Optim.* 41 (2003), 1748–1755](https://doi.org/10.1137/S0363012901390099), Theorem 1.1.
- [J.-M. Coron, *Control and Nonlinearity*, Math. Surveys Monogr. 136, AMS, 2007](https://doi.org/10.1090/surv/136), Chapter 6, Section 6.2.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 4, Section 4.7.
