# Triple Momentum Method and its IQC dissipation certificate

The Triple Momentum Method of Van Scoy, Freeman, and Lynch, designed directly from the IQC dissipation LMI, converges globally on $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$ ($0 < \mu < L < \infty$) at the accelerated linear rate $\|x_k - x_\star\| \le C (1 - \sqrt{\mu/L})^k \|x_0 - x_\star\|$, improving the exponent of Nesterov's constant-step method by a factor of two.

Let $0 < \mu < L < \infty$ with $\kappa = L/\mu > 1$, and set $\rho := 1 - \frac{1}{\sqrt{\kappa}} = 1 - \sqrt{\mu/L} \in (0, 1)$. Define the three momentum and step parameters

$$
\alpha := \frac{1 + \rho}{L}, \qquad \beta := \frac{\rho^2}{2 - \rho}, \qquad \gamma := \frac{\rho^2}{(1 + \rho)(2 - \rho)}, \qquad \delta := \frac{\rho^2}{1 - \rho^2}.
$$

Starting from $\xi_0 = \xi_{-1} \in \mathbb{R}^d$, the **Triple Momentum Method** updates

$$
\xi_{k+1} = (1 + \beta)\xi_k - \beta \xi_{k-1} - \alpha \nabla f(y_k), \qquad y_k = (1 + \gamma)\xi_k - \gamma \xi_{k-1}, \qquad x_k = (1 + \delta)\xi_k - \delta \xi_{k-1}.
$$

Then for every $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with unique minimizer $x_\star$, the explicit $2 \times 2$ rank-$1$ quadratic storage function plus weighted off-by-one IQC dissipation inequality holds with rate $\rho = 1 - \sqrt{\mu/L}$, certifying

$$
\|x_k - x_\star\| \le C(\kappa)\left(1 - \sqrt{\frac{\mu}{L}}\right)^k \|\xi_0 - x_\star\|, \qquad f(x_k) - f(x_\star) \le \tilde{C}(\kappa)\left(1 - \sqrt{\frac{\mu}{L}}\right)^{2k} \|\xi_0 - x_\star\|^2
$$

for all $k \ge 0$ (where $C(\kappa), \tilde{C}(\kappa) > 0$ depend only on $\mu$ and $L$). Every denominator $2 - \rho > 1$, $1 + \rho > 1$, and $1 - \rho^2 > 0$ is strictly positive. In contrast to Nesterov's constant-step method (whose objective gap decays as $(1 - \sqrt{\mu/L})^k$), Triple Momentum halves the asymptotic iteration complexity to $\frac{1}{2}\sqrt{\kappa}\log(1/\varepsilon)$, matching the quadratic lower bound up to a factor of $2$ in the exponent.

## Depends on

- [Lur'e feedback formulation of iterative optimization algorithms](lure-feedback-formulation-of-iterative-algorithms.md)
- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Proof depends on

- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- B. Van Scoy, R. A. Freeman, and K. M. Lynch, "The fastest known globally convergent first-order method for minimizing strongly convex functions," *IEEE Control Systems Letters* 2(1):49–54, 2018, Theorem 1, [doi:10.1109/LCSYS.2017.2722406](https://doi.org/10.1109/LCSYS.2017.2722406).
