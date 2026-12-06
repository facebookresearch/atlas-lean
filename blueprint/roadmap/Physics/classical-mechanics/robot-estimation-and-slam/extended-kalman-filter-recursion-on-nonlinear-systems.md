# Extended Kalman filter recursion for nonlinear state-space models

The discrete-time Extended Kalman Filter (EKF) propagates a Gaussian approximation $(\hat x_k^+, P_k^+)$ of the state of a nonlinear dynamical system $x_{k+1} = f(x_k, u_k) + w_k$, $z_k = h(x_k) + v_k$ by propagating means through the nonlinear maps and propagating covariances through their first-order Jacobians evaluated at the current estimate.

Consider a discrete-time nonlinear state-space model with $C^1$ process map $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$, $C^1$ measurement map $h : \mathbb{R}^n \to \mathbb{R}^p$, and zero-mean uncorrelated process and measurement noises $w_k, v_k$ with design/noise covariance matrices $Q_k \succeq 0$ and $R_k \succ 0$:

$$
x_{k+1} = f(x_k, u_k) + w_k, \qquad z_k = h(x_k) + v_k.
$$

Given initial estimate $(\hat x_0^+, P_0^+)$ with $P_0^+ \succeq 0$, the **Extended Kalman Filter (EKF)** defines $(\hat x_k^-, P_k^-)$ and $(\hat x_k^+, P_k^+)$ recursively for $k \ge 0$ by:

1. **Prediction step.** With process Jacobian $F_k = \partial_x f(\hat x_k^+, u_k) \in \mathbb{R}^{n \times n}$,

    $$
    \hat x_{k+1}^- = f(\hat x_k^+, u_k), \qquad P_{k+1}^- = F_k P_k^+ F_k^\top + Q_k.
    $$

2. **Measurement update step.** With measurement Jacobian $H_{k+1} = \partial_x h(\hat x_{k+1}^-) \in \mathbb{R}^{p \times n}$ and innovation covariance $S_{k+1} = H_{k+1} P_{k+1}^- H_{k+1}^\top + R_{k+1} \succ 0$,

    $$
    K_{k+1} = P_{k+1}^- H_{k+1}^\top S_{k+1}^{-1}, \qquad \hat x_{k+1}^+ = \hat x_{k+1}^- + K_{k+1}\big(z_{k+1} - h(\hat x_{k+1}^-)\big),
    $$

    $$
    P_{k+1}^+ = (I_n - K_{k+1} H_{k+1}) P_{k+1}^- (I_n - K_{k+1} H_{k+1})^\top + K_{k+1} R_{k+1} K_{k+1}^\top.
    $$

## Depends on

- [Joseph-form covariance update and positive-semidefinite preservation](joseph-form-covariance-update-and-psd-preservation.md)
- [Bayesian filtering equations](../../../Probability/bayesian-statistics/bayesian-filtering-equations.md)

## Proof depends on

- [Joseph-form covariance update and positive-semidefinite preservation](joseph-form-covariance-update-and-psd-preservation.md)

## Sources

- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 4, Section 4.2.3, Extended Kalman filter, pp. 100–103.
- K. Reif, S. Günther, E. Yaz, and R. Unbehauen, *Stochastic Stability of the Discrete-Time Extended Kalman Filter*, IEEE Transactions on Automatic Control 44(4) (1999), 714–728, [doi:10.1109/9.754809](https://doi.org/10.1109/9.754809), discrete-time EKF formulation.
