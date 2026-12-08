# Local exponential stability of the discrete-time extended Kalman filter

Under nonsingularity and uniform boundedness of the linearization Jacobians, uniform positive-definiteness bounds on $P_k^-$ and filter design matrices $Q_k, R_k$, and quadratic Taylor remainder bounds, the discrete-time EKF estimation error is locally exponentially bounded in mean square for sufficiently small initial error and true noise covariances.

Consider the discrete-time nonlinear stochastic system $x_{k+1} = f(x_k, u_k) + w_k$, $z_k = h(x_k) + v_k$ filtered in one-step predictor form $\hat x_{k+1}^- = f(\hat x_k^-, u_k) + K_k(z_k - h(\hat x_k^-))$ with gain $K_k = F_k P_k^- H_k^\top (H_k P_k^- H_k^\top + R_k)^{-1}$, $F_k = \partial_x f(\hat x_k^-, u_k)$, $H_k = \partial_x h(\hat x_k^-)$, filter design matrices $Q_k, R_k$, and prediction error $\tilde x_k = x_k - \hat x_k^-$. Define the Taylor linearization remainders

$$
\varphi(x, \hat x, u) = f(x, u) - f(\hat x, u) - F(\hat x, u)(x - \hat x), \qquad \chi(x, \hat x) = h(x) - h(\hat x) - H(\hat x)(x - \hat x).
$$

Assume there exist positive constants $\bar f, \bar h, \underline p, \bar p, \underline q, \underline r > 0$ and remainder bounds $\kappa_\varphi, \kappa_\chi > 0$ on radii $\varepsilon_\varphi, \varepsilon_\chi > 0$ such that for all $k \ge 0$:

1. **Nonsingular bounded Jacobians and bounded covariances.** $F_k$ is nonsingular with $\|F_k\|_2 \le \bar f$, $\|H_k\|_2 \le \bar h$, $\underline p I_n \preceq P_k^- \preceq \bar p I_n$, and the filter design matrices satisfy $Q_k \succeq \underline q I_n$ and $R_k \succeq \underline r I_p$.

2. **Quadratic linearization remainders.** $\|\varphi(x, \hat x, u)\|_2 \le \kappa_\varphi \|x - \hat x\|_2^2$ whenever $\|x - \hat x\|_2 \le \varepsilon_\varphi$, and $\|\chi(x, \hat x)\|_2 \le \kappa_\chi \|x - \hat x\|_2^2$ whenever $\|x - \hat x\|_2 \le \varepsilon_\chi$.

**Theorem (Reif–Günther–Yaz–Unbehauen, 1999).** Under assumptions 1–2, there exist thresholds $\varepsilon > 0$ and $\delta > 0$ such that whenever the initial error satisfies $\|\tilde x_0\|_2 \le \varepsilon$ and the true noise covariances satisfy $\operatorname{Cov}(w_k) \preceq \delta I_n$ and $\operatorname{Cov}(v_k) \preceq \delta I_p$ for all $k \ge 0$ (these true noise covariances are distinct from the filter design matrices $Q_k, R_k$), the EKF estimation error $\tilde x_k$ is **exponentially bounded in mean square**, so that for some $\eta, \mu > 0$ and $\theta \in (0, 1)$,

$$
\mathbb{E}\big[\|\tilde x_k\|_2^2\big] \le \eta\theta^k\|\tilde x_0\|_2^2 + \mu,
$$

and in the noise-free case ($w_k \equiv 0, v_k \equiv 0$) $\tilde x_k \to 0$ exponentially.

**Proof.** Consider the stochastic Lyapunov candidate $V_k(\tilde x_k) = \tilde x_k^\top (P_k^-)^{-1} \tilde x_k$, bounded between $\bar p^{-1}\|\tilde x_k\|_2^2$ and $\underline p^{-1}\|\tilde x_k\|_2^2$. Writing the linear predictor transition matrix $A_k = F_k - K_k H_k$, the Riccati recursion satisfies

$$
P_{k+1}^- = A_k P_k^- A_k^\top + K_k R_k K_k^\top + Q_k \succeq A_k P_k^- A_k^\top + \underline q I_n.
$$

Using nonsingularity of $F_k$ (so $A_k = F_k(I_n + P_k^- H_k^\top R_k^{-1} H_k)^{-1}$ is invertible) together with the uniform covariance bounds yields a strict uniform contraction of the inverse-covariance metric for some $\alpha \in (0, 1)$:

$$
A_k^\top (P_{k+1}^-)^{-1} A_k \preceq (1 - \alpha) (P_k^-)^{-1}.
$$

For sufficiently small $\|\tilde x_k\|_2$, the higher-order remainder terms from $\varphi, \chi$ are dominated by $\frac{\alpha}{2} V_k(\tilde x_k)$, leaving

$$
\mathbb{E}\big[V_{k+1}(\tilde x_{k+1}) \mid \tilde x_k\big] \le \left(1 - \frac{\alpha}{2}\right) V_k(\tilde x_k) + c\delta,
$$

whose iteration yields exponential mean-square boundedness (and exponential convergence when $\delta = 0$).

## Depends on

- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)

## Proof depends on

- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)
- [Joseph-form covariance update and positive-semidefinite preservation](joseph-form-covariance-update-and-psd-preservation.md)

## Sources

- K. Reif, S. Günther, E. Yaz, and R. Unbehauen, *Stochastic Stability of the Discrete-Time Extended Kalman Filter*, IEEE Transactions on Automatic Control 44(4) (1999), 714–728, [doi:10.1109/9.754809](https://doi.org/10.1109/9.754809), local exponential mean-square stability of the discrete-time EKF.
