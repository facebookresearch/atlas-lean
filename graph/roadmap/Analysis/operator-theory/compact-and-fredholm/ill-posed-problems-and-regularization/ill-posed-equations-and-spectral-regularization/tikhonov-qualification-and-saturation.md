# Qualification and saturation of Tikhonov regularization

Tikhonov–Phillips regularization has exact qualification $\nu_0 = 1$, achieving the optimal rate $O(\delta^{2\nu/(2\nu+1)})$ for $0 < \nu \le 1$ (up to $O(\delta^{2/3})$ at $\nu = 1$) and saturating at $O(\delta^{2/3})$ for compact operators with infinite-dimensional range.

**Theorem.** Let $T : H_1 \to H_2$ be a nonzero bounded linear operator between complex Hilbert spaces, and for $\alpha > 0$ let $x_\alpha^\delta = (T^* T + \alpha I)^{-1} T^* y^\delta$ be the unique minimizer of the [Tikhonov functional](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/tikhonov-functional.md).

1. **Exact filter constants:** The Tikhonov filter $g_\alpha(\lambda) = (\lambda + \alpha)^{-1}$ satisfies $\sup_{\lambda > 0} \sqrt{\lambda} g_\alpha(\lambda) = \frac{1}{2\sqrt{\alpha}}$ (so $\gamma = 1/2$), and its residual $r_\alpha(\lambda) = \frac{\alpha}{\lambda + \alpha}$ satisfies, for every $0 < \nu \le 1$,

$$
\sup_{\lambda > 0} \lambda^\nu r_\alpha(\lambda) = \nu^\nu (1 - \nu)^{1 - \nu} \alpha^\nu \le \alpha^\nu \qquad (0^0 := 1),
$$

so Tikhonov regularization has qualification $\nu_0 = 1$ (attained at $\nu = 1$ with $\omega_1 = 1$), and, for every $0 < \nu \le 1$, every $x^\dagger \in \mathcal{X}_{\nu, E}$ ($E > 0$) and every $y^\delta$ with $\|y^\delta - T x^\dagger\| \le \delta$, achieves $\|x_{\alpha(\delta)}^\delta - x^\dagger\| = O(E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)})$ with $\alpha(\delta) \asymp (\delta / E)^{2/(2\nu+1)}$.
2. **Groetsch saturation theorem:** Let $x_\alpha = (T^* T + \alpha I)^{-1} T^* T x^\dagger$ be the noise-free Tikhonov solution for $x^\dagger \in (\ker T)^\perp$. If $\|x_\alpha - x^\dagger\| = o(\alpha)$ along a sequence $\alpha_n \to 0^+$, then $x^\dagger = 0$. Consequently, if $T$ is compact with infinite-dimensional range, then for any a priori rule $\alpha(\delta) \to 0^+$ with $\sup_{\|y^\delta - T x^\dagger\| \le \delta} \|x_{\alpha(\delta)}^\delta - x^\dagger\| = o(\delta^{2/3})$ as $\delta \to 0^+$, necessarily $x^\dagger = 0$: the worst-case rate cannot improve beyond $O(\delta^{2/3})$ even when $x^\dagger \in \mathcal{X}_{\nu, E}$ with $\nu > 1$.

## Depends on

- [Spectral filter regularization and qualification](spectral-filter-regularization.md)
- [Optimal convergence rates for spectral filter regularization](spectral-filter-optimal-convergence-rate.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Solvability of the Tikhonov normal equations](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-tikhonov-normal-equations.md)

## Proof depends on

- [Optimal convergence rates for spectral filter regularization](spectral-filter-optimal-convergence-rate.md)
- [Solvability of the Tikhonov normal equations](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-tikhonov-normal-equations.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 5.1.
- C. W. Groetsch, *The Theory of Tikhonov Regularization for Fredholm Equations of the First Kind*, Pitman, 1984: Chapter 2; summarized in [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Section 5.1.
