# Mean and second-moment bounds for discrete Gaussians above twice the smoothing parameter

Let `$0 < \varepsilon < 1$`, `$s > 0$` and `$s \ge 2\eta_\varepsilon(L)$`, `$c \in E$` a center and `$u \in E$` a unit vector, with `$L$` a discrete full-rank lattice in a finite-dimensional real inner-product space `$E$` of dimension `$n=\dim_{\mathbb R}E$`, equipped with its Borel measurable structure. For `$x \leftarrow D_{L,s,c}$`, take `$D_{L,s,c}$` to be a probability mass function on `$L$` satisfying `$D_{L,s,c}(x)=\operatorname{ofReal}(\rho_{s,c}(x))/\sum_{y\in L}\operatorname{ofReal}(\rho_{s,c}(y))$`, where `$\rho_{s,c}(x)=\exp(-\pi\|x-c\|^2/s^2)$` and the normalization is in the extended nonnegative reals. Expectations are Bochner integrals against its associated measure. The centered vector `$x-c$` and squared norm `$\|x-c\|^2$` are integrable, and:

$$\bigl|\mathbb{E}\langle x - c, u\rangle\bigr| \le \frac{\varepsilon}{1-\varepsilon}s, \qquad \Bigl|\mathbb{E}[\langle x - c, u\rangle^2] - \frac{s^2}{2\pi}\Bigr| \le \frac{\varepsilon}{1-\varepsilon}s^2,$$

$$\bigl\|\mathbb{E}[x - c]\bigr\|^2 \le \Bigl(\frac{\varepsilon}{1-\varepsilon}\Bigr)^2 s^2 n, \qquad \mathbb{E}\|x - c\|^2 \le \Bigl(\frac{1}{2\pi} + \frac{\varepsilon}{1-\varepsilon}\Bigr)s^2 n.$$

## Expansion

Statement prerequisites:

- [Smoothing parameter of a lattice](smoothing-parameter.md)

## Sources

- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on Computing 37(1), 2007.
