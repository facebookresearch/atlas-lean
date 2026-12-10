# Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws

For a linear $2 \times 2$ hyperbolic balance law with spatially varying speeds and zero-order coupling $M(x)$, replacing constant exponentials by positive spatially dependent weights $p_1(x), p_2(x)$ satisfying a differential Lyapunov inequality yields exponential $L^2$ stability.

Let $L > 0$, let $\lambda_1, \lambda_2 \in C^1([0, L]; (0, \infty))$, let $M = (m_{ij}) \in C^0([0, L]; \mathbb{R}^{2 \times 2})$, and consider the nonuniform $2 \times 2$ linear hyperbolic balance law on $(0, L) \times (0, \infty)$:

$$
\partial_t \xi_1 + \lambda_1(x)\, \partial_x \xi_1 = m_{11}(x)\, \xi_1 + m_{12}(x)\, \xi_2, \qquad \partial_t \xi_2 - \lambda_2(x)\, \partial_x \xi_2 = m_{21}(x)\, \xi_1 + m_{22}(x)\, \xi_2,
$$

with scalar boundary feedback $\xi_1(0, t) = k_0\, \xi_2(0, t)$ and $\xi_2(L, t) = k_L\, \xi_1(L, t)$. Suppose there exist $C^1$ positive weights $p_1, p_2 : [0, L] \to (0, \infty)$ and a constant $\nu > 0$ such that:

1. (**Boundary dissipativity.**) At $x = 0$ and $x = L$,

$$
k_0^2\, \lambda_1(0)\, p_1(0) \le \lambda_2(0)\, p_2(0), \qquad k_L^2\, \lambda_2(L)\, p_2(L) \le \lambda_1(L)\, p_1(L).
$$

2. (**Interior matrix dissipation inequality.**) For every $x \in [0, L]$, the symmetric $2 \times 2$ matrix

$$
Q(x) = \begin{pmatrix} -(\lambda_1 p_1)'(x) - 2 p_1(x) m_{11}(x) & -p_1(x) m_{12}(x) - p_2(x) m_{21}(x) \\ -p_1(x) m_{12}(x) - p_2(x) m_{21}(x) & (\lambda_2 p_2)'(x) - 2 p_2(x) m_{22}(x) \end{pmatrix}
$$

satisfies $Q(x) \ge \nu\, \operatorname{diag}(p_1(x), p_2(x))$ in the Loewner order.

Then the weighted quadratic functional $V(\xi) = \int_0^L \bigl(p_1(x) \xi_1^2 + p_2(x) \xi_2^2\bigr)\,dx$ satisfies $\frac{d}{dt} V(\xi(\cdot, t)) \le -\nu V(\xi(\cdot, t))$, so the equilibrium $\xi \equiv 0$ is exponentially stable in $L^2((0, L); \mathbb{R}^2)$.

## Depends on

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Sources

- [G. Bastin and J.-M. Coron, On boundary feedback stabilization of non-uniform linear $2 \times 2$ hyperbolic systems over a bounded interval, *Systems Control Lett.* 60 (2011), 900–906](https://doi.org/10.1016/j.sysconle.2011.07.008), Theorem 1.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 5, Proposition 5.2.
