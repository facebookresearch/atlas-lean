# IQC convergence certificate and global instability of Polyak's Heavy-Ball method

Polyak's Heavy-Ball method achieves the accelerated quadratic rate $\frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} + \sqrt{\mu}}$ locally on quadratics, yet its optimal quadratic tuning can fail to converge globally on $\mathcal{F}_{\mu, L}(\mathbb{R})$ by entering a non-decaying limit cycle, while dynamic IQC LMIs certify global linear convergence for conservative parameter ranges.

Let $0 < \mu < L < \infty$ with condition number $\kappa = L/\mu > 1$, and consider Polyak's Heavy-Ball method $x_{k+1} = x_k + \beta(x_k - x_{k-1}) - \alpha \nabla f(x_k)$ on $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$.

1. **Failure of global convergence for quadratic-optimal Heavy-Ball:** For the quadratic-optimal tuning $\alpha = \frac{4}{(\sqrt{L} + \sqrt{\mu})^2}$ and $\beta = \left(\frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} + \sqrt{\mu}}\right)^2$, when $\kappa = L/\mu$ is sufficiently large (e.g., $\mu = 1$, $L = 25$, so $\alpha = 1/9$ and $\beta = 4/9$), there exists a continuously differentiable piecewise-quadratic function $f \in \mathcal{F}_{\mu, L}(\mathbb{R})$ whose continuous piecewise-linear derivative satisfies $f''(x) \in [\mu, L]$ almost everywhere—specifically with slope $f''(x) = L = 25$ outside $[1, 2]$ and $f''(x) = \mu = 1$ on $(1, 2)$—and initial iterates $(x_0, x_1)$ such that the Heavy-Ball trajectory enters an exact periodic $3$-cycle and never converges to the unique minimizer $x_\star$.
2. **Global IQC convergence certification:** For any $(\alpha, \beta)$ such that the augmented Lur'e interconnection with the sector IQC and weighted off-by-one (or Zames–Falb) IQC admits a feasible solution $(P \succ 0, \lambda \ge 0)$ to the $\rho$-exponential dissipation LMI ($\rho \in (0, 1)$), Heavy-Ball converges globally and linearly on all of $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with rate $\rho$. Combining the sector and off-by-one IQCs certifies global linear convergence for step sizes strictly smaller than the quadratic-optimal boundary; because IQC LMIs provide sufficient conditions only, infeasibility of an LMI is inconclusive and instability must be established separately via explicit counterexamples such as the $3$-cycle above.

## Depends on

- [Canonical Lur'e state-space realizations of GD, Heavy-Ball, and Nesterov AGD](lure-realizations-of-gd-heavy-ball-and-nesterov.md)
- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Proof depends on

- [Weighted off-by-one dynamic IQC for smooth strongly convex gradients](weighted-off-by-one-iqc-for-smooth-strongly-convex-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 4.6 and Proposition 13, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
- B. T. Polyak, "Some methods of speeding up the convergence of iteration methods," *USSR Computational Mathematics and Mathematical Physics* 4(5):1–17, 1964, [doi:10.1016/0041-5553(64)90137-5](https://doi.org/10.1016/0041-5553(64)90137-5).
