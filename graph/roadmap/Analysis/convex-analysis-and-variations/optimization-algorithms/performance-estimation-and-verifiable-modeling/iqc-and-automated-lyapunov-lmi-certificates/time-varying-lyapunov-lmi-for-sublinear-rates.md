# Time-varying dissipation LMI for sublinear convergence rates

For non-strongly convex smooth optimization ($f \in \mathcal{F}_{0, L}(\mathbb{R}^d)$, $\mu = 0$), a sequence of time-varying quadratic-plus-objective Lyapunov functions $V_k = a_k(f(x_k) - f(x_\star)) + \xi_k^\top (P_k \otimes I_d)\xi_k$ governed by step-indexed dissipation LMIs certifies sublinear $O(1/a_k)$ convergence rates, including $O(1/k)$ for gradient descent and $O(1/k^2)$ for Nesterov acceleration.

Let $L > 0$, let $f \in \mathcal{F}_{0, L}(\mathbb{R}^d)$ attain its global minimum at $x_\star$, and consider a possibly time-varying Lur'e iteration $\xi_{k+1} = (A_k \otimes I_d)\xi_k + (B_k \otimes I_d)u_k$, $y_k = (C_k \otimes I_d)\xi_k$, $u_k = \nabla f(y_k)$ (with equilibrium $\xi_\star$). Let $(a_k)_{k \ge 0}$ be a positive nondecreasing scalar sequence and $(P_k)_{k \ge 0}$ a sequence of symmetric positive semidefinite matrices $P_k \in \mathbb{S}^n_+$. Define the time-varying Lyapunov function

$$
V_k := a_k \bigl(f(x_k) - f(x_\star)\bigr) + (\xi_k - \xi_\star)^\top (P_k \otimes I_d)(\xi_k - \xi_\star).
$$

If at every step $k \ge 0$ there exist nonnegative interpolation multipliers $\lambda_k^{(1)}, \lambda_k^{(2)} \ge 0$ such that the time-varying **dissipation LMI**

$$
\begin{pmatrix} A_k^\top P_{k+1} A_k - P_k & A_k^\top P_{k+1} B_k \\ B_k^\top P_{k+1} A_k & B_k^\top P_{k+1} B_k \end{pmatrix} + \Delta_{f, k}(a_k, a_{k+1}, \lambda_k) \preceq 0
$$

holds (where $\Delta_{f, k}$ collects the quadratic terms of the $\mathcal{F}_{0, L}$ interpolation inequalities balancing $a_{k+1}(f(x_{k+1}) - f_\star) - a_k(f(x_k) - f_\star)$), then $V_{k+1} \le V_k$ for every $k \ge 0$, and therefore

$$
f(x_N) - f(x_\star) \le \frac{V_0}{a_N} \qquad \forall N \ge 1.
$$

Proof telescopes $V_N \le V_{N-1} \le \dots \le V_0$ and drops the nonnegative quadratic term $(\xi_N - \xi_\star)^\top(P_N \otimes I_d)(\xi_N - \xi_\star) \ge 0$. Instantiating $a_k = k + 1$ recovers the $O(1/k)$ rate of gradient descent, while $a_k = \frac{(k + 1)(k + 2)}{4}$ recovers Nesterov's $O(1/k^2)$ rate.

## Depends on

- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [One step of the accelerated gradient method does not increase its Lyapunov function](../../accelerated-gradient-methods/accelerated-lyapunov-step.md)

## Proof depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- M. Fazlyab, A. Ribeiro, M. Morari, and V. M. Preciado, "Analysis of optimization algorithms via integral quadratic constraints: nonstrongly convex problems," *SIAM Journal on Optimization* 28(3):2654–2689, 2018, Theorem 3.1 and Section 4, [doi:10.1137/17M1136845](https://doi.org/10.1137/17M1136845).
- B. Hu and L. Lessard, "Dissipativity theory for Nesterov's accelerated method," *Proceedings of the 34th International Conference on Machine Learning (ICML 2017)*, PMLR 70:1549–1557, 2017, Section 4.1, Theorem 7, and Section 4.2, Lemma 8 and Theorem 9, [PMLR v70](https://proceedings.mlr.press/v70/hu17a.html).
