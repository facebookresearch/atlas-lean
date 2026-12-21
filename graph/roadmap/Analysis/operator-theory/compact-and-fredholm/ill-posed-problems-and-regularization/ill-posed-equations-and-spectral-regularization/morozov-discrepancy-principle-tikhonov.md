# Morozov's discrepancy principle for Tikhonov regularization

Morozov's discrepancy principle selects the Tikhonov regularization parameter $\alpha > 0$ a posteriori as the unique root of the residual equation $\|T x_\alpha^\delta - y^\delta\| = \tau \delta$ for a fixed tolerance factor $\tau > 1$.

Let $T : H_1 \to H_2$ be a bounded linear operator between complex Hilbert spaces, let $Q : H_2 \to \overline{\operatorname{range}(T)}$ be the orthogonal projection, and for $\alpha > 0$ let $x_\alpha^\delta = (T^* T + \alpha I)^{-1} T^* y^\delta$ be the unique Tikhonov minimizer. Fix $\tau > 1$ and $\delta > 0$.

**Monotonicity and unique root.** Suppose $y^\delta \in H_2$ satisfies

$$
\|(I - Q) y^\delta\| < \tau \delta < \|y^\delta\|.
$$

(In particular, if $y^\dagger = T x^\dagger \in \operatorname{range}(T)$ and $\|y^\delta - y^\dagger\| \le \delta$, then $\|(I - Q) y^\delta\| = \|(I - Q)(y^\delta - y^\dagger)\| \le \delta < \tau \delta$, so the left inequality holds automatically whenever $\|y^\delta\| > \tau \delta$.) Then the discrepancy function $\phi(\alpha) := \|T x_\alpha^\delta - y^\delta\|$ is continuous and strictly increasing on $(0, \infty)$, with

$$
\lim_{\alpha \to 0^+} \phi(\alpha) = \|(I - Q) y^\delta\|, \qquad \lim_{\alpha \to \infty} \phi(\alpha) = \|y^\delta\|.
$$

Hence there exists a unique $\alpha = \alpha(\delta, y^\delta) > 0$, called the **Morozov discrepancy parameter**, solving

$$
\|T x_\alpha^\delta - y^\delta\| = \tau \delta.
$$

**Proof sketch.** From $y^\delta - T x_\alpha^\delta = \alpha(T T^* + \alpha I)^{-1} y^\delta$, the spectral theorem for $T T^*$ shows that $\phi(\alpha)^2 = \|(I-Q)y^\delta\|^2 + \int_{(0, \|T\|^2]} \bigl(\frac{\alpha}{\lambda + \alpha}\bigr)^2 d\mu_{Q y^\delta}(\lambda)$. Because $\|y^\delta\| > \|(I - Q)y^\delta\|$ forces $Q y^\delta \ne 0$, the integrand is strictly increasing in $\alpha$ with limits $0$ as $\alpha \to 0^+$ and $1$ as $\alpha \to \infty$; dominated convergence and the intermediate value theorem yield the unique root.

## Depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Solvability of the Tikhonov normal equations](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-tikhonov-normal-equations.md)

## Proof depends on

- [Solvability of the Tikhonov normal equations](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-tikhonov-normal-equations.md)
- [Tikhonov normal operator is invertible](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/is-unit-tikhonov-operator.md)
- [Tikhonov solutions tend to zero as the parameter grows](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/tendsto-tikhonov-solution-zero.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- V. A. Morozov, [*Methods for Solving Incorrectly Posed Problems*](https://doi.org/10.1007/978-1-4612-5280-1), Springer, 1984: Chapter 1.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 4.3.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
