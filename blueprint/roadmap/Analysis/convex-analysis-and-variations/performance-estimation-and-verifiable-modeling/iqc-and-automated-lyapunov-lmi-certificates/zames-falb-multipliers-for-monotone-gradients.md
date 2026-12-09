# Discrete-time Zames–Falb dynamic IQCs for gradients of convex functions

For every $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ ($0 \le \mu < L < \infty$) and every finite-impulse-response or $\ell_1$ multiplier $H(z) = 1 - \sum_{j=1}^{m} h_j z^{-j}$ with nonnegative weights $h_j \ge 0$ satisfying $\sum_{j=1}^{m} h_j \rho^{-2j} \le 1$ (for $\rho \in (0, 1]$), the filtered residual sequence defines a valid $\rho$-hard dynamic IQC for $\nabla f$.

Let $0 \le \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with minimizer $y_\star$ ($u_\star = 0$), let $\rho \in (0, 1]$, and let $h_1, \dots, h_m \ge 0$ satisfy $\sum_{j=1}^{m} h_j \rho^{-2j} \le 1$ (causal finite-horizon $\rho$-weighted Zames–Falb condition). Define $w_k := u_k - \mu(y_k - y_\star)$ and $v_k := L(y_k - y_\star) - u_k$ for $k \ge 0$, with $v_k = 0$ for $k < 0$. Then for every horizon $N \ge 0$,

$$
\sum_{k=0}^{N} \rho^{-2k} \left\langle w_k,\; v_k - \sum_{j=1}^{m} h_j v_{k-j} \right\rangle \ge 0.
$$

Proof generalizes the weighted off-by-one IQC ($m = 1$, $h_1 = \bar{\rho}^2$): define the shifted potential $\tilde{\phi}(y) := f(y) - f(y_\star) - \frac{\mu}{2}\|y - y_\star\|^2 \in \mathcal{F}_{0, L - \mu}(\mathbb{R}^d)$ (satisfying $\tilde{\phi}(y_\star) = 0$ and $\nabla \tilde{\phi}(y_k) = w_k$) and set $p_k := (L - \mu)\tilde{\phi}(y_k) - \frac{1}{2}\|w_k\|^2 \ge 0$. For every lag $j \ge 1$ and $k \ge j$, the $\mathcal{F}_{0, L - \mu}$ interpolation inequality between $y_k$ and $y_{k-j}$ yields $\langle w_k, v_k - v_{k-j} \rangle \ge p_k - p_{k-j}$, and for $k < j$ we have $\langle w_k, v_k \rangle \ge p_k$. Taking the weighted sum with coefficients $h_j \ge 0$ and $(1 - \sum_{j=1}^m h_j)\langle w_k, v_k \rangle \ge (1 - \sum_{j=1}^m h_j) p_k$ gives $\langle w_k, v_k - \sum_{j=1}^m h_j v_{k-j} \rangle \ge p_k - \sum_{j=1}^m h_j p_{k-j}$. Summing with weights $\rho^{-2k}$ leaves coefficient $\rho^{-2k}\bigl(1 - \sum_{j=1}^{\min(m, N-k)} h_j \rho^{-2j}\bigr) \ge 0$ on every $p_k \ge 0$. In the unweighted ($\rho = 1$) infinite-horizon case, acausal multipliers $\sum_{j \neq 0} h_j \le 1$ ($h_j \ge 0$) also hold by cyclic monotonicity of $\nabla \tilde{\phi}$.

## Depends on

- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Proof depends on

- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- G. Zames and P. L. Falb, "Stability conditions for systems with monotone and slope-restricted nonlinearities," *SIAM Journal on Control* 6(1):89–108, 1968, [doi:10.1137/0306007](https://doi.org/10.1137/0306007).
- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Lemma 8 and Lemma 10, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
