# Delta-hyperbolicity of H^d and curvature scaling

This page is about hyperbolic space in the hyperboloid model, for any dimension $d \ge 2$ and curvature $\kappa < 0$. It asks whether its distance satisfies a relaxed four-point condition with one uniform constant, and how the smallest such constant depends on the curvature.

**Setting.** For curvature $\kappa < 0$ and dimension $d \ge 2$, the hyperboloid model is $\mathbb H^d = \{x \in \mathbb R^{d+1} : \langle x, x\rangle = -1, x_0 > 0\}$, where $x = (x_0, x_1, \dots, x_d)$, with Lorentz product $\langle x, y\rangle = -x_0y_0 + \sum_{i \ge 1}x_iy_i$ and distance

$$d_\kappa(x, y) = \frac{1}{\sqrt{-\kappa}}\operatorname{arcosh}\big(-\langle x, y\rangle\big).$$

A metric space with distance $d$ is **$\delta$-hyperbolic** if every quadruple of points $x, y, z, w$ satisfies the relaxed four-point condition

$$d(x,w) + d(y,z) \le \max\{d(x,y) + d(z,w),\, d(x,z) + d(y,w)\} + 2\delta;$$

$\delta = 0$ is exactly the four-point condition. Let $\delta_{d,\kappa}$ denote the minimal constant, that is, the least $\delta$ such that $\mathbb H^d$ with distance $d_\kappa$ is $\delta$-hyperbolic; so $\delta_{d,-1}$ is this constant for curvature $-1$.

**Theorem.** For every $d \ge 2$ and $\kappa < 0$, $\mathbb H^d$ with curvature $\kappa$ is $\delta$-hyperbolic, and the minimal constant scales as $\delta_{d,\kappa} = \delta_{d,-1}/\sqrt{-\kappa}$; in particular $\delta_{d,\kappa} \to 0$ as $\kappa \to -\infty$.

## Depends on

None.

## Proof depends on

None.

## Expansion

All hyperbolic spaces of constant curvature $\kappa$ are rescalings of the unit-curvature space by the factor $1/\sqrt{-\kappa}$, and the four-point defect scales linearly with distances, which gives the scaling of $\delta$.

## Sources

- M. Macaulay, A. Darling, M. Fourment, "Fidelity of hyperbolic space for Bayesian phylogenetic inference", PLoS Computational Biology 19(4) (2023) e1011084, Theorem 1, <https://doi.org/10.1371/journal.pcbi.1011084>, PMCID PMC10166537.
