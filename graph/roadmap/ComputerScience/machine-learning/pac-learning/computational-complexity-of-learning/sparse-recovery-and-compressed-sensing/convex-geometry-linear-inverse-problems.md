# Atomic norm recovery with Gaussian-width sample complexity

For an atomic norm and Gaussian measurements, exact recovery holds with probability $1 - e^{-t^2/2}$ once the number of measurements exceeds $(w + t)^2 + 1$, where $w$ is the Gaussian width of the tangent cone intersected with the sphere.

Let $\mathcal{A} \subseteq \mathbb{R}^p$ be a compact, centrally symmetric atomic set whose convex hull contains the origin in its interior, so the atomic gauge $\|x\|_{\mathcal{A}} = \inf\{t > 0 : x \in t\operatorname{conv}\mathcal{A}\}$ is a norm. For $x^\star \in \mathbb{R}^p$ let $T = T_{\mathcal{A}}(x^\star)$ be the tangent cone (the closure of the cone of descent directions) and $w = w(T \cap S^{p-1})$ its Gaussian width, with $w(\emptyset) = 0$ when $T = \{0\}$. Let $\Phi \in \mathbb{R}^{n \times p}$ have i.i.d. $N(0, 1/n)$ entries and $\lambda_n = \mathbb{E}\|g\|_2$ for $g \sim N(0, I_n)$, so $\lambda_n \ge n/\sqrt{n+1}$.

**Theorem (Chandrasekaran-Recht-Parrilo-Willsky).** (i) If $n \ge w^2 + 1$, then $x^\star$ is the unique minimizer of $\|x\|_{\mathcal{A}}$ subject to $\Phi x = \Phi x^\star$ with probability at least $1 - \exp(-\frac12(\lambda_n - w)^2)$; in particular $n \ge (w + t)^2 + 1$ gives probability at least $1 - e^{-t^2/2}$. (ii) For noisy observations $y = \Phi x^\star + \omega$ with $\|\omega\|_2 \le \delta$ and $\varepsilon \in (0,1)$, if $n \ge (w^2 + 3/2)/(1 - \varepsilon)^2$, then with probability at least $1 - \exp(-\frac12(\lambda_n - w - \sqrt n\,\varepsilon)^2)$ every minimizer $\hat x$ of $\|x\|_{\mathcal{A}}$ subject to $\|\Phi x - y\|_2 \le \delta$ satisfies $\|\hat x - x^\star\|_2 \le 2\delta/\varepsilon$.

## Expansion

Recovery holds when the null space of $\Phi$ meets the tangent cone only at the origin, which follows when the minimum of $\|\Phi u\|$ over $u \in T \cap S^{p-1}$ is positive. Gordon's escape-through-the-mesh inequality gives $\mathbb{E}\min \ge \lambda_n - w$ and Gaussian concentration of the Lipschitz minimum gives the stated exponential failure probabilities; the noisy statement uses a lower bound $\varepsilon$ on the restricted minimum singular value. A good expansion adds pages for tangent cones of atomic norms and Gordon's escape theorem.

## Depends on

- [Gordon's escape-through-a-mesh inequality](../../../../../StatisticalMechanics/spin-glasses/gaussian-comparison-and-cgmt/gordon-escape-through-a-mesh.md)

## Proof depends on

- [Gordon's escape-through-a-mesh inequality](../../../../../StatisticalMechanics/spin-glasses/gaussian-comparison-and-cgmt/gordon-escape-through-a-mesh.md)
- [Convex Gaussian Min-Max Theorem (CGMT)](../../../../../StatisticalMechanics/spin-glasses/gaussian-comparison-and-cgmt/convex-gaussian-min-max-theorem.md)

## Sources

- Venkat Chandrasekaran, Benjamin Recht, Pablo A. Parrilo, Alan S. Willsky, *The convex geometry of linear inverse problems*, Foundations of Computational Mathematics 12(6) (2012), Corollaries 3.3 and 3.4 with the escape-through-the-mesh argument (Section 3). <https://doi.org/10.1007/s10208-012-9135-7>
