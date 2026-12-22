# Chambolle's predual projection formulation of the ROF model

By Fenchel–Moreau duality on $L^2(\Omega)$, the Fenchel conjugate of distributional total variation is the indicator of the closed divergence ball $K$, and the unique Rudin–Osher–Fatemi minimizer is $u_\alpha = f - \Pi_{\alpha K}(f)$, where $\Pi_{\alpha K}$ is the $L^2$-orthogonal projection onto $\alpha K$.

**Theorem (Chambolle, 2004).** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded open domain with Lipschitz boundary, and define the closed convex set $K \subseteq L^2(\Omega)$ by

$$
K := \overline{\bigl\{ \operatorname{div} g : g \in C_c^1(\Omega; \mathbb{R}^d),\ \|g\|_{L^\infty(\Omega; \mathbb{R}^d)} \le 1 \bigr\}}^{L^2(\Omega)}.
$$

1. **Fenchel conjugate of $\operatorname{TV}$:** On $L^2(\Omega)$, the Fenchel conjugate of $J(u) := \operatorname{TV}(u; \Omega)$ is the indicator function $\iota_K$ of $K$ ($0$ on $K$, $+\infty$ outside $K$).
2. **Dual projection formula:** For every $f \in L^2(\Omega)$ and $\alpha > 0$, the unique ROF minimizer $u_\alpha$ satisfies

$$
u_\alpha = f - \Pi_{\alpha K}(f),
$$

where $\Pi_{\alpha K}(f) := \arg\min_{v \in \alpha K} \|f - v\|_{L^2(\Omega)}^2$ is the $L^2$-orthogonal projection of $f$ onto $\alpha K$. Equivalently, $f - u_\alpha \in \alpha \partial J(u_\alpha)$ and $\langle f - u_\alpha, u_\alpha \rangle_{L^2} = \alpha \operatorname{TV}(u_\alpha; \Omega)$.

**Proof.** By definition, $J(u) = \sup_{v \in K} \langle u, v \rangle_{L^2} = (\iota_K)^*(u)$ for every $u \in L^2(\Omega)$ (since $K$ is symmetric, closed, and convex). By the Fenchel–Moreau theorem on $L^2(\Omega)$, $J^* = (\iota_K)^{**} = \iota_K$, and $(\alpha J)^* = \iota_{\alpha K}$. By Fermat's rule, $u_\alpha$ minimizes $\frac{1}{2}\|u - f\|_{L^2}^2 + \alpha J(u)$ iff $p := f - u_\alpha \in \partial(\alpha J)(u_\alpha)$, which by Fenchel–Young duality is equivalent to $u_\alpha \in \partial \iota_{\alpha K}(p)$, i.e., $p \in \alpha K$ and $\langle f - p, v - p \rangle_{L^2} \le 0$ for all $v \in \alpha K$. This variational inequality characterizes $p = \Pi_{\alpha K}(f)$ uniquely, yielding $u_\alpha = f - \Pi_{\alpha K}(f)$.

## Depends on

- [Rudin–Osher–Fatemi total-variation denoising model](rudin-osher-fatemi-denoising-model.md)
- [Existence, uniqueness, nonexpansiveness, and maximum principle for the ROF minimizer](rof-existence-uniqueness-and-stability.md)
- [Fenchel conjugate](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

- [Existence, uniqueness, nonexpansiveness, and maximum principle for the ROF minimizer](rof-existence-uniqueness-and-stability.md)
- [Fenchel–Moreau theorem](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)
- [Fermat's rule for convex functions](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md)

## Sources

- A. Chambolle, [*An algorithm for total variation minimization and applications*](https://doi.org/10.1023/B:JMIV.0000011325.36760.1e), J. Math. Imaging Vision 20(1–2) (2004), 89–97: Section 2.
