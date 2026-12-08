# Pointwise convergence of graph Laplacians under non-uniform sampling density

When sample points on an embedded Riemannian submanifold $M \subset \mathbb{R}^D$ are drawn from a non-uniform smooth density $p > 0$, standard unnormalized, random-walk, and symmetric normalized graph Laplacians converge to distinct weighted differential operators carrying an explicit density-gradient drift term.

Let $M \subset \mathbb{R}^D$ be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary, let $X_1, \dots, X_n$ be i.i.d. samples from a strictly positive density $p \in C^3(M)$, and let $\eta$ be a smooth or compactly supported radial kernel with moments $m_0, m_2 > 0$ (write $C_\eta = m_2 / (2 m_0) > 0$). Let $f \in C^3(M)$ and let $\varepsilon_n \to 0$ with $n \varepsilon_n^{m+2} / \log n \to +\infty$. Then at every fixed $x \in M$, as $n \to \infty$, the three [geometric graph Laplacians](geometric-graph-laplacians.md) satisfy almost surely (with $\Delta_M = \operatorname{div}_g \circ \operatorname{grad}_g$):

1. *Unnormalized Laplacian:*

$$\frac{1}{m_0} (L_{n, \varepsilon_n}^{\mathrm{un}} f)(x) \longrightarrow C_\eta\Bigl(-p(x)\, \Delta_M f(x) - 2\, \langle \nabla_M p(x), \nabla_M f(x)\rangle_g\Bigr) = -\frac{C_\eta}{p(x)}\, \operatorname{div}_g\bigl(p^2 \nabla_M f\bigr)(x).$$

2. *Random-walk Laplacian:*

$$(L_{n, \varepsilon_n}^{\mathrm{rw}} f)(x) \longrightarrow C_\eta\left(-\Delta_M f(x) - \frac{2}{p(x)}\, \langle \nabla_M p(x), \nabla_M f(x)\rangle_g\right) = -\frac{C_\eta}{p(x)^2}\, \operatorname{div}_g\bigl(p^2 \nabla_M f\bigr)(x).$$

3. *Symmetric normalized Laplacian:*

$$(L_{n, \varepsilon_n}^{\mathrm{sym}} f)(x) \longrightarrow -\frac{C_\eta}{p(x)^{3/2}}\, \operatorname{div}_g\!\left(p^2 \nabla_M\bigl(p^{-1/2} f\bigr)\right)(x) = C_\eta\left(-\Delta_M f(x) - \frac{1}{p(x)}\, \langle \nabla_M p(x), \nabla_M f(x)\rangle_g + \left(\frac{\Delta_M(p^{1/2})(x)}{p(x)^{1/2}} + \frac{\|\nabla_M p(x)\|_g^2}{2\, p(x)^2}\right) f(x)\right),$$

which vanishes identically on $f = p^{1/2}$ (mirroring $L_{n,\varepsilon_n}^{\mathrm{sym}}(D^{1/2}\mathbf{1}) = 0$). In all three standard normalizations, non-uniformity of $p$ introduces a first-order drift proportional to $\nabla_M \log p$ that biases the limit away from the intrinsic Laplace–Beltrami operator $-\Delta_M$.

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)
- [Belkin–Niyogi pointwise convergence of the Gaussian graph Laplacian](belkin-niyogi-pointwise-convergence.md)

## Proof depends on

- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)
- [Belkin–Niyogi pointwise convergence of the Gaussian graph Laplacian](belkin-niyogi-pointwise-convergence.md)

## Sources

- M. Hein, J.-Y. Audibert, and U. von Luxburg, [Graph Laplacians and their convergence on random neighborhood graphs](https://www.jmlr.org/papers/v8/hein07a.html), *Journal of Machine Learning Research* 8 (2007), 1325–1370, Theorem 27 and Table 1 (pp. 1353–1356).
- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, §3.
