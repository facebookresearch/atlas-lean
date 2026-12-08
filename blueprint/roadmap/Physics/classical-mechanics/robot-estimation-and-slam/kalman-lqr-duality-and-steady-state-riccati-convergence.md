# Kalman–LQR duality and steady-state Riccati convergence

The discrete-time Kalman prediction covariance recursion is algebraically identical to the discrete-time LQR Riccati recursion under the transpose duality $(A, B, Q_c, R_c) = (F^\top, H^\top, G Q G^\top, R)$; hence under detectability of $(H, F)$ and stabilizability of $(F, G Q^{1/2})$, the error covariance converges globally to a unique stabilizing steady-state matrix $P_\infty^-$.

Consider a time-invariant discrete-time linear stochastic system $x_{k+1} = F x_k + G w_k$, $z_k = H x_k + v_k$ with $F \in \mathbb{R}^{n \times n}$, $G \in \mathbb{R}^{n \times r}$, $H \in \mathbb{R}^{p \times n}$, $Q \in \mathbb{R}^{r \times r}$ symmetric positive semidefinite ($G Q G^\top = C_q^\top C_q$), and $R \in \mathbb{R}^{p \times p}$ symmetric positive definite. Starting from any symmetric positive-semidefinite initial covariance $P_0^- \succeq 0$, the predicted error covariance obeys the **filter Riccati recursion**

$$
P_{k+1}^- = \mathcal{R}_f(P_k^-) = G Q G^\top + F P_k^- F^\top - F P_k^- H^\top (H P_k^- H^\top + R)^{-1} H P_k^- F^\top,
$$

with time-varying predictor gain $L_k = F P_k^- H^\top (H P_k^- H^\top + R)^{-1}$.

**Theorem (Kalman–LQR duality and Riccati convergence).**

1. **Exact duality.** Under the substitution $(A, B, Q_c, R_c) = (F^\top, H^\top, G Q G^\top, R)$, the filter Riccati map $\mathcal{R}_f(P)$ coincides identically with the discrete-time LQR Riccati map

    $$
    \mathcal{R}(P) = Q_c + A^\top P A - A^\top P B (R_c + B^\top P B)^{-1} B^\top P A;
    $$

    moreover, $(H, F)$ is detectable iff $(F^\top, H^\top)$ is stabilizable, and $(F, G Q^{1/2})$ is stabilizable iff $(C_q, F^\top)$ is detectable.

2. **Global convergence and exponential stability.** If $(H, F)$ is detectable and $(F, G Q^{1/2})$ is stabilizable, then there exists a unique symmetric positive-semidefinite stabilizing solution $P_\infty^- = \mathcal{R}_f(P_\infty^-)$ such that the steady-state closed-loop error matrix $F - L_\infty H$ ($L_\infty = F P_\infty^- H^\top (H P_\infty^- H^\top + R)^{-1}$) is Schur stable (spectral radius $< 1$), and for every $P_0^- \succeq 0$, $\lim_{k \to \infty} P_k^- = P_\infty^-$.

**Proof.** Substituting $A = F^\top$, $B = H^\top$, $Q_c = G Q G^\top = C_q^\top C_q$, and $R_c = R$ into $\mathcal{R}(P)$ produces $\mathcal{R}_f(P)$ verbatim. Because a matrix and its transpose have the same spectrum, existence of $L$ making $F - L H$ Schur stable is equivalent to existence of $K = -L^\top$ making $F^\top + H^\top K$ Schur stable, and symmetrically for $(F, G Q^{1/2})$ versus $(C_q, F^\top)$. Applying the discrete-time LQR Riccati convergence theorem to the dual tuple $(F^\top, H^\top, C_q, R)$ directly yields existence, uniqueness, global convergence $P_k^- \to P_\infty^-$ from every $P_0^- \succeq 0$, and Schur stability of $(F^\top - H^\top L_\infty^\top)^\top = F - L_\infty H$.

## Depends on

- [Kalman filter linear MMSE optimality without Gaussianity](kalman-filter-linear-mmse-optimality.md)
- [The Riccati recursion converges to the stabilizing solution](../../../ComputerScience/machine-learning/mdp-policy-gradient-and-td-learning/linear-quadratic-regulator/riccati-recursion-converges-to-the-stabilizing-solution.md)

## Proof depends on

- [Kalman filter linear MMSE optimality without Gaussianity](kalman-filter-linear-mmse-optimality.md)
- [The Riccati recursion converges to the stabilizing solution](../../../ComputerScience/machine-learning/mdp-policy-gradient-and-td-learning/linear-quadratic-regulator/riccati-recursion-converges-to-the-stabilizing-solution.md)

## Background

- [Observer-based stabilization: the separation principle](../../../Analysis/control-theory/observability-of-linear-systems/observer-based-stabilization-separation-principle.md): linear observer/controller duality.

## Sources

- R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal of Basic Engineering 82(1) (1960), 35–45, [doi:10.1115/1.3662552](https://doi.org/10.1115/1.3662552), filtering–control duality.
- R. E. Kalman and R. S. Bucy, *New Results in Linear Filtering and Prediction Theory*, Journal of Basic Engineering 83(1) (1961), 95–108, [doi:10.1115/1.3658902](https://doi.org/10.1115/1.3658902), Riccati stability and convergence.
- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 3, Section 3.3, Recursive discrete-time filtering, pp. 58–70.
