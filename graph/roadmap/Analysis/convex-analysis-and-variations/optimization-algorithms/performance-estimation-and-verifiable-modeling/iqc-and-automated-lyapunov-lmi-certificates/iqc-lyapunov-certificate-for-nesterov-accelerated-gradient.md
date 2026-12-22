# Dissipation LMI Lyapunov certificate for strongly convex Nesterov acceleration

Nesterov's constant-momentum accelerated gradient method on $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$ ($0 < \mu < L < \infty$) is certified to converge globally and linearly at accelerated rate $f(x_k) - f(x_\star) \le O\bigl((1 - \sqrt{\mu/L})^k\bigr)$ by an explicit small-dimensional dissipation LMI coupling a quadratic state energy with the objective suboptimality.

Let $0 < \mu < L < \infty$ with $\kappa = L/\mu > 1$, and consider Nesterov's constant-step accelerated gradient method with $\alpha = 1/L$ and $\beta = \gamma = \frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}$:

$$
y_k = x_k + \beta(x_k - x_{k-1}), \qquad x_{k+1} = y_k - \frac{1}{L}\nabla f(y_k) \qquad (k \ge 0).
$$

Augmenting the Lur'e state $\xi_k = (x_k - x_\star, x_{k-1} - x_\star)^\top$ with the objective-gap supply rate $s_k = (f(x_{k+1}) - f(x_\star)) - \rho^2(f(x_k) - f(x_\star))$ via the $\mathcal{F}_{\mu, L}$ interpolation inequalities on $\{y_k, x_k, x_\star\}$ (equivalently the Hu–Lessard dissipativity formulation), there exists an explicit $2 \times 2$ positive semidefinite matrix $P \in \mathbb{S}^2_+$ and nonnegative multipliers certifying the **storage-function dissipation inequality**

$$
V_{k+1} \le \rho^2 V_k, \qquad V_k := \bigl(f(x_k) - f(x_\star)\bigr) + \xi_k^\top (P \otimes I_d) \xi_k, \qquad \rho^2 = 1 - \sqrt{\frac{\mu}{L}}
$$

for every $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ and every $k \ge 0$. Furthermore, pairing the two-state Lur'e realization with the one-state weighted off-by-one IQC yields a $3 \times 3$ storage matrix $P \succ 0$ in a $4 \times 4$ state-space dissipation LMI certifying $\|x_k - x_\star\| \le C \rho_{\text{IQC}}^k \|x_0 - x_\star\|$ with $\rho_{\text{IQC}} \le \sqrt{1 - \sqrt{\mu/L}}$ (strictly beating the gradient-descent rate $\frac{\kappa - 1}{\kappa + 1}$ for all large $\kappa$).

## Depends on

- [Canonical Lur'e state-space realizations of GD, Heavy-Ball, and Nesterov AGD](lure-realizations-of-gd-heavy-ball-and-nesterov.md)
- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Linear rate of the accelerated gradient method for strongly convex functions](../../accelerated-gradient-methods/accelerated-strongly-convex-rate.md)

## Proof depends on

- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 4.5 and Proposition 12, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
- B. Hu and L. Lessard, "Dissipativity theory for Nesterov's accelerated method," *Proceedings of the 34th International Conference on Machine Learning (ICML 2017)*, PMLR 70:1549–1557, 2017, Section 3.1, Lemma 3, Theorem 4 and equation (17), [PMLR v70](https://proceedings.mlr.press/v70/hu17a.html).
