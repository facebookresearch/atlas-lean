# Dissipation LMI certifying linear convergence via hard IQCs

If the augmented state-space system $(\hat{A}, \hat{B}, \hat{C}, \hat{D})$ combining an iterative algorithm $G$ and a $\rho$-hard IQC filter $\Psi$ admits a positive definite matrix $P \succ 0$ and multiplier $\lambda \ge 0$ satisfying the $\rho$-exponential dissipation LMI, then the algorithm converges linearly at rate $\rho$ with explicit constant $\sqrt{\kappa(P)}$.

Let $G = (A, B, C, D)$ be the Lur'e realization of an iterative algorithm interconnected with $\Delta = \nabla f$ having equilibrium $(\xi_\star, y_\star, u_\star)$, and suppose $\Delta$ satisfies a $\rho$-hard IQC $(\Psi, M)$ for $\rho \in (0, 1)$. Form the augmented error system with combined state $\hat{\xi}_k := (\xi_k - \xi_\star, \zeta_k)^\top \in \mathbb{R}^{(n + n_\Psi)d}$ and output $z_k = (\hat{C} \otimes I_d)\hat{\xi}_k + (\hat{D} \otimes I_d)(u_k - u_\star)$, governed by $\hat{\xi}_{k+1} = (\hat{A} \otimes I_d)\hat{\xi}_k + (\hat{B} \otimes I_d)(u_k - u_\star)$ with $\zeta_0 = 0$. Suppose there exist a symmetric matrix $P \in \mathbb{S}^{n + n_\Psi}$ with $P \succ 0$ and a scalar $\lambda \ge 0$ satisfying the **dissipation linear matrix inequality**

$$
\begin{pmatrix} \hat{A}^\top P \hat{A} - \rho^2 P & \hat{A}^\top P \hat{B} \\ \hat{B}^\top P \hat{A} & \hat{B}^\top P \hat{B} \end{pmatrix} + \lambda \begin{pmatrix} \hat{C}^\top \\ \hat{D}^\top \end{pmatrix} M \begin{pmatrix} \hat{C} & \hat{D} \end{pmatrix} \preceq 0.
$$

Then for every initial state $\xi_0 \in \mathbb{R}^{nd}$ and every $N \ge 0$,

$$
\|\xi_N - \xi_\star\|_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\,\rho^N \|\xi_0 - \xi_\star\|_2.
$$

Proof: multiplying the LMI on left and right by $(\hat{\xi}_k^\top, \tilde{u}_k^\top)$ gives the one-step dissipation inequality $\hat{\xi}_{k+1}^\top (P \otimes I_d)\hat{\xi}_{k+1} - \rho^2 \hat{\xi}_k^\top (P \otimes I_d)\hat{\xi}_k + \lambda z_k^\top (M \otimes I_d) z_k \le 0$. Multiplying by $\rho^{-2(k+1)}$ and summing from $k = 0$ to $N - 1$ telescopes to

$$
\rho^{-2N}\hat{\xi}_N^\top (P \otimes I_d)\hat{\xi}_N - \hat{\xi}_0^\top (P \otimes I_d)\hat{\xi}_0 + \frac{\lambda}{\rho^2}\sum_{k=0}^{N-1} \rho^{-2k} z_k^\top (M \otimes I_d) z_k \le 0.
$$

By the $\rho$-hard IQC property and $\lambda \ge 0$, the sum is nonnegative, so $\hat{\xi}_N^\top(P \otimes I_d)\hat{\xi}_N \le \rho^{2N} \hat{\xi}_0^\top(P \otimes I_d)\hat{\xi}_0$. Using $\zeta_0 = 0$ and $\lambda_{\min}(P)\|\hat{\xi}_N\|^2 \le \hat{\xi}_N^\top(P \otimes I_d)\hat{\xi}_N$ yields the bound. Multiple $\rho$-hard IQCs $(\Psi_j, M_j)$ combine additively via $\sum_j \lambda_j \ge 0$.

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Pointwise and dynamic discrete-time integral quadratic constraints](pointwise-and-dynamic-integral-quadratic-constraints.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Proof depends on

- [Pointwise and dynamic discrete-time integral quadratic constraints](pointwise-and-dynamic-integral-quadratic-constraints.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Theorem 4, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
