# Existence, uniqueness, nonexpansiveness, and maximum principle for the ROF minimizer

For every $f \in L^2(\Omega)$ and $\alpha > 0$, the Rudin–Osher–Fatemi functional admits a unique minimizer $u_\alpha(f) \in L^2(\Omega) \cap \mathrm{BV}(\Omega)$ that preserves the spatial mean, obeys the $L^\infty$ maximum principle, and is $L^2$-nonexpansive in $f$.

**Theorem.** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded open domain with Lipschitz boundary, and fix $\alpha > 0$.

1. **Existence and uniqueness:** For every $f \in L^2(\Omega)$, there exists a unique $u_\alpha(f) \in L^2(\Omega) \cap \mathrm{BV}(\Omega)$ minimizing $\mathcal{F}_\alpha(u; f) = \frac{1}{2}\|u - f\|_{L^2(\Omega)}^2 + \alpha \operatorname{TV}(u; \Omega)$.
2. **Mean preservation:** $\int_\Omega u_\alpha(f)(x)\, dx = \int_\Omega f(x)\, dx$.
3. **$L^2$-nonexpansiveness (contraction):** For any $f_1, f_2 \in L^2(\Omega)$, $\|u_\alpha(f_1) - u_\alpha(f_2)\|_{L^2(\Omega)} \le \|f_1 - f_2\|_{L^2(\Omega)}$.
4. **Maximum principle:** If $m \le f(x) \le M$ for a.e. $x \in \Omega$ ($m, M \in \mathbb{R}$), then $m \le u_\alpha(f)(x) \le M$ for a.e. $x \in \Omega$.

**Proof sketch.** Since $\operatorname{TV}(\cdot; \Omega)$ is proper, convex, and $L^2$-lower semicontinuous (via $L^1$ lower semicontinuity on bounded $\Omega$), $\mathcal{F}_\alpha(\cdot; f)$ is coercive, strictly convex, and weakly lower semicontinuous on the Hilbert space $L^2(\Omega)$, yielding unique existence and nonexpansiveness as the proximal operator $\operatorname{prox}_{\alpha \operatorname{TV}}$. Replacing $u_\alpha$ by $u_\alpha + c$ ($c \in \mathbb{R}$) leaves $\operatorname{TV}$ unchanged while varying $\frac{1}{2}\|u_\alpha + c - f\|_{L^2}^2$, so stationarity at $c = 0$ gives $\int_\Omega (u_\alpha - f)\, dx = 0$. By the coarea formula, truncating $u_\alpha$ to $[m, M]$ drops the threshold integral outside $[m, M]$ and hence does not increase $\operatorname{TV}$, while strictly decreasing $\|u - f\|_{L^2}^2$ unless $u_\alpha \in [m, M]$ a.e., giving (4).

## Depends on

- [Rudin–Osher–Fatemi total-variation denoising model](rudin-osher-fatemi-denoising-model.md)
- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md)

## Proof depends on

- [Rudin–Osher–Fatemi total-variation denoising model](rudin-osher-fatemi-denoising-model.md)
- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md)
- [Fleming–Rishel coarea formula for $\mathrm{BV}(\Omega)$ functions](coarea-formula-for-bv-functions.md)
- [The proximal map of a lower semicontinuous convex function](../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)

## Sources

- A. Chambolle and P.-L. Lions, [*Image recovery via total variation minimization and related problems*](https://doi.org/10.1007/s002110050258), Numer. Math. 76(2) (1997), 167–188: Section 2.
- R. Acar and C. R. Vogel, [*Analysis of bounded variation penalty methods for ill-posed problems*](https://doi.org/10.1088/0266-5611/10/6/003), Inverse Problems 10(6) (1994), 1217–1229: Section 2.
