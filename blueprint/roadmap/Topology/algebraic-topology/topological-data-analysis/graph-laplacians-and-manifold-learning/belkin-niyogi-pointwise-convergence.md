# Belkin–Niyogi pointwise convergence of the Gaussian graph Laplacian

For $n$ points sampled uniformly at random from a compact $m$-dimensional embedded Riemannian submanifold $M \subset \mathbb{R}^D$ of volume $V$, the rescaled Gaussian graph Laplacian applied to a smooth function $f$ converges pointwise to $-\frac{1}{V}\Delta_M f$ as $\varepsilon_n \to 0$ at an admissible rate.

Let $M \subset \mathbb{R}^D$ be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary with volume $V = \mathrm{vol}_M(M) > 0$, and let $X_1, \dots, X_n$ be i.i.d. uniform samples on $M$ (constant density $p(x) = 1/V$). Fix $x \in M$ and consider the unnormalized Gaussian graph Laplacian with kernel $W_{ij} = \exp(-\|X_i - X_j\|_2^2 / (4\varepsilon_n^2))$ (writing $t_n = \varepsilon_n^2$ in Belkin–Niyogi's heat-time notation):

$$(L_{n, \varepsilon_n} f)(x) = \frac{1}{(4\pi)^{m/2}\, n\, \varepsilon_n^{m+2}} \sum_{j=1}^n \exp\!\left(-\frac{\|x - X_j\|_2^2}{4\varepsilon_n^2}\right)\bigl(f(x) - f(X_j)\bigr).$$

Let $f \in C^3(M)$. In Belkin–Niyogi (2008), for $t_n = \varepsilon_n^2 = n^{-1/(m + 2 + \alpha)}$ with any $\alpha > 0$ (that is, $\varepsilon_n = n^{-1/(2(m + 2 + \alpha))}$), and more generally for any bandwidth sequence satisfying $\varepsilon_n \to 0$ and $n\, \varepsilon_n^{m+2} / \log n \to +\infty$ (Hein–Audibert–von Luxburg 2007, Theorem 27, giving almost-sure convergence),

$$(L_{n, \varepsilon_n} f)(x) \xrightarrow{\;\mathbb{P}\;} -\frac{1}{V}\, \Delta_M f(x)$$

(equivalently $+\frac{1}{V}(-\Delta_M f)(x)$ for the positive semidefinite Laplacian $-\Delta_M$, where $\Delta_M = \operatorname{div}_g \circ \operatorname{grad}_g$ is the [Laplace–Beltrami operator](../../../../Geometry/riemannian-geometry/laplace-beltrami-operator/laplacian.md)). The extrinsic curvature potential $\omega(x)$ cancels identically between $f(x) G_\varepsilon(1)(x)$ and $G_\varepsilon(f)(x)$, with bias $O(\varepsilon_n)$ (or $O(\varepsilon_n^2)$ for $f \in C^4(M)$) and variance $O((n\varepsilon_n^{m+2})^{-1})$.

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)
- [Laplace–Beltrami operator](../../../../Geometry/riemannian-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)

## Sources

- M. Belkin and P. Niyogi, [Towards a theoretical foundation for Laplacian-based manifold methods](https://doi.org/10.1016/j.jcss.2007.08.006), *Journal of Computer and System Sciences* 74 (2008), 1289–1308, Theorem 3.1 (p. 1296).
- M. Hein, J.-Y. Audibert, and U. von Luxburg, [Graph Laplacians and their convergence on random neighborhood graphs](https://www.jmlr.org/papers/v8/hein07a.html), *Journal of Machine Learning Research* 8 (2007), 1325–1370, Theorem 27.
