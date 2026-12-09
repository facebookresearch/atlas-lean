# Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems

For a 1D quasilinear strictly hyperbolic conservation law with smooth boundary feedback $y_{\mathrm{in}} = G(y_{\mathrm{out}})$, the linearized dissipative condition $\rho_1(G'(0)) < 1$ guarantees local exponential stability of the zero equilibrium in the Sobolev space $H^2(0, L)$.

Let $L > 0$, $n = m + p \ge 1$, and consider the 1D quasilinear hyperbolic system $\partial_t \xi + \Lambda(\xi)\, \partial_x \xi = 0$ on $(0, L) \times (0, \infty)$ in diagonal (or smoothly diagonalizable) form near $\xi = 0$, where $\Lambda(\xi) = \operatorname{diag}(\Lambda_+(\xi), -\Lambda_-(\xi))$ is $C^2$ with $\Lambda_+(0) > 0$ and $\Lambda_-(0) > 0$. Impose $C^2$ nonlinear boundary feedback

$$
\begin{pmatrix} \xi_+(0, t) \\ \xi_-(L, t) \end{pmatrix} = G\!\begin{pmatrix} \xi_+(L, t) \\ \xi_-(0, t) \end{pmatrix}, \qquad G(0) = 0,
$$

with linearized boundary coupling matrix $K = DG(0) \in \mathbb{R}^{n \times n}$. Suppose $\rho_1(K) < 1$. Then there exist constants $\delta > 0$, $C \ge 1$, and $\gamma > 0$ such that for every initial condition $\xi_0 \in H^2((0, L); \mathbb{R}^n)$ satisfying $\|\xi_0\|_{H^2(0, L)} \le \delta$ and the zero- and first-order boundary compatibility conditions at $x = 0$ and $x = L$, the closed-loop system admits a unique global classical solution $\xi \in C^0([0, \infty); H^2((0, L); \mathbb{R}^n))$ satisfying

$$
\|\xi(\cdot, t)\|_{H^2(0, L)} \le C\, e^{-\gamma t}\, \|\xi_0\|_{H^2(0, L)} \qquad \text{for all } t \ge 0.
$$

The proof constructs a composite strict Lyapunov functional $V_2(\xi) = V(\xi) + V(\partial_t \xi) + V(\partial_{tt} \xi)$ using exponentially weighted $L^2$ norms of the state and its first two time derivatives, absorbs quadratic nonlinearities via the 1D Sobolev embedding $H^1(0, L) \hookrightarrow L^\infty(0, L)$, and converts time derivatives back to spatial $H^2$ norms using the non-zero characteristic speeds.

## Depends on

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Sources

- [J.-M. Coron, G. Bastin, and B. d'Andréa-Novel, Dissipative boundary conditions for one-dimensional nonlinear hyperbolic systems, *SIAM J. Control Optim.* 47 (2008), 1460–1498](https://doi.org/10.1137/070706847), Section 1, Theorem 1.1.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 4, Theorem 4.3.
