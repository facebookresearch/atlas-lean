# Exact worst-case PEP convergence rates of the proximal gradient method

For $F = f + g$ with $f \in \mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$) and $g \in \mathcal{F}_{0, \infty}(H)$, the proximal gradient method ($0 < h < 2/L$) attains exact worst-case rates $\|x_N - x_\star\| \le \rho(h)^N\|x_0 - x_\star\|$ and $F(x_N) - F(x_\star) \le \rho(h)^{2N}(F(x_0) - F(x_\star))$ with $\rho(h) = \max(|1 - hL|, |1 - h\mu|)$.

Let $H$ be a real Hilbert space, let $0 < \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(H)$, let $g \in \mathcal{F}_{0, \infty}(H)$ be proper, lower semicontinuous, and convex, and let $x_\star$ be the unique minimizer of $F = f + g$. For any fixed step size $0 < h < 2/L$ with $\rho(h) := \max(|1 - hL|, |1 - h\mu|) \in (0, 1)$, the proximal gradient iterates $x_{k+1} = \operatorname{prox}_{h g}(x_k - h\nabla f(x_k))$ satisfy for all $N \ge 0$:

$$
\|x_N - x_\star\| \le \rho(h)^N \|x_0 - x_\star\|, \qquad F(x_N) - F(x_\star) \le \rho(h)^{2N} \bigl(F(x_0) - F(x_\star)\bigr).
$$

Moreover, when $\mu = 0$ and $0 < h \le 1/L$ (assuming $F$ attains its minimum at $x_\star$), the exact worst-case sublinear objective rate is

$$
F(x_N) - F(x_\star) \le \frac{L \|x_0 - x_\star\|^2}{4 N h L + 2}.
$$

Every one of these bounds is tight (attained already when $g \equiv 0$, showing that adding an arbitrary nonsmooth convex proximal term $g$ does not degrade the worst-case rate of gradient descent). Proof combines the $\mathcal{F}_{\mu, L}$ interpolation inequalities on $f$ with the $\mathcal{F}_{0, \infty}$ subdifferential inequalities on $g$ (specifically using $g(x_{k+1}) - g(x_\star) \le \langle s_{k+1}, x_{k+1} - x_\star \rangle$ and firm nonexpansiveness of $\operatorname{prox}_{h g}$ for distance contraction, and dual PEP multipliers on $(f, g)$ for objective contraction).

## Depends on

- [Proximal gradient (forward-backward) method](proximal-gradient-method-definition.md)
- [Exact function-value PEP rate of fixed-step gradient descent](exact-gd-strongly-convex-function-value-rate.md)
- [Exact sublinear PEP rate of fixed-step gradient descent](exact-gd-smooth-convex-sublinear-pep-rate.md)

## Proof depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Convex interpolability via piecewise-linear extension](../function-and-operator-interpolation/convex-interpolability-via-piecewise-linear-extension.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case convergence rates of the proximal gradient method for composite convex minimization," *Journal of Optimization Theory and Applications* 178(2):455–476, 2018, Theorems 3, 4, and 5, [doi:10.1007/s10957-018-1298-1](https://doi.org/10.1007/s10957-018-1298-1).
- M. Teboulle and Y. Vaisbourd, "An elementary approach to tight worst case complexity analysis of gradient based methods," *Mathematical Programming* 201(1–2):63–96, 2023, Theorem 3 and Section 4 (composite extension for $0 < h \le 1/L$), [doi:10.1007/s10107-022-01899-0](https://doi.org/10.1007/s10107-022-01899-0).
