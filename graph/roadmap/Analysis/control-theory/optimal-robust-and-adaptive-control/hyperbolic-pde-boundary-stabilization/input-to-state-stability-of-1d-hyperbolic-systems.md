# Input-to-state stability of 1D hyperbolic systems with boundary disturbances

Under the dissipative boundary condition $\rho_\infty(K) < 1$ (respectively $\rho_1(K) < 1$), a linear 1D hyperbolic system with additive boundary disturbances is input-to-state stable (ISS) in the sup norm (respectively $L^2$ norm) with explicit exponential decay and disturbance gain bounds.

Let $L > 0$, $m + p = n \ge 1$, and consider the linear diagonal hyperbolic system $\partial_t \xi_+ + \Lambda_+(x)\partial_x \xi_+ = 0$, $\partial_t \xi_- - \Lambda_-(x)\partial_x \xi_- = 0$ on $(0, L) \times (0, \infty)$ with disturbed boundary feedback

$$
\begin{pmatrix} \xi_+(0, t) \\ \xi_-(L, t) \end{pmatrix} = K \begin{pmatrix} \xi_+(L, t) \\ \xi_-(0, t) \end{pmatrix} + d(t),
$$

where $d \in L^\infty((0, \infty); \mathbb{R}^n)$ is a bounded boundary disturbance.

1. (**Sup-norm ISS (Bastin–Coron–Hayat 2021).**) If $\rho_\infty(K) < 1$, then there exist constants $C \ge 1$, $\gamma > 0$, and $G > 0$ (independent of $\xi_0$ and $d$) such that for every $\xi_0 \in C^0([0, L]; \mathbb{R}^n)$ (or $L^\infty$) and every $t \ge 0$,

$$
\|\xi(\cdot, t)\|_{L^\infty(0, L)} \le C\, e^{-\gamma t}\, \|\xi_0\|_{L^\infty(0, L)} + G\, \|d\|_{L^\infty(0, t)}.
$$

2. (**$L^2$-norm ISS (Prieur–Mazenc 2012; Bastin–Coron 2016).**) If $\rho_1(K) < 1$, then the strict weighted $L^2$ Lyapunov functional satisfies an ISS-Lyapunov dissipation inequality with respect to boundary disturbances $d$, yielding constants $C_2 \ge 1$, $\gamma_2 > 0$, and $G_2 > 0$ such that $\|\xi(\cdot, t)\|_{L^2(0, L)} \le C_2 e^{-\gamma_2 t} \|\xi_0\|_{L^2(0, L)} + G_2 \|d\|_{L^\infty(0, t)}$ for all $t \ge 0$.

## Depends on

- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)
- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)

## Proof depends on

- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)
- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)

## Sources

- [G. Bastin, J.-M. Coron, and A. Hayat, Input-to-State Stability in sup norms for hyperbolic systems with boundary disturbances, *Nonlinear Anal.* 208 (2021), 112300](https://doi.org/10.1016/j.na.2021.112300), Theorems 1 and 2.
- [C. Prieur and F. Mazenc, ISS-Lyapunov functions for time-varying hyperbolic systems of balance laws, *Math. Control Signals Systems* 24 (2012), 111–134](https://doi.org/10.1007/s00498-012-0074-2), Theorem 1.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 2, Section 2.4.
