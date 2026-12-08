# Gamma-convergence of random geometric graph Dirichlet energies

On $n$ i.i.d. samples from a continuous positive density $\rho$ on a bounded Lipschitz domain $D \subset \mathbb{R}^d$ ($d \ge 2$) or a compact embedded submanifold, the rescaled graph Dirichlet energies $\Gamma$-converge in $TL^2$ almost surely to the weighted continuum Dirichlet energy whenever $\varepsilon_n \gg (\log n)^{p_d} n^{-1/d}$.

Let $d \ge 2$ and let $D \subset \mathbb{R}^d$ be an open, bounded, connected set with Lipschitz boundary. Let $X_1, X_2, \dots$ be i.i.d. samples from a probability measure $\nu$ on $D$ with continuous density $\rho$ bounded above and below by positive constants $0 < m \le \rho(x) \le M < +\infty$, and let $\nu_n = \frac{1}{n}\sum_{i=1}^n \delta_{X_i}$ be the empirical measure. Fix a radial kernel $\eta \colon [0, +\infty) \to [0, +\infty)$ satisfying the García Trillos–Slepčev kernel assumptions (nonincreasing, positive and continuous at $0$, finite second moment) and put

$$\sigma_\eta = \int_{\mathbb{R}^d} |h_1|^2\, \eta(\|h\|_2)\,dh \in (0, +\infty).$$

Define the discrete graph Dirichlet energy on $u \in L^2(D, \nu_n)$ by

$$G_{n, \varepsilon_n}(u) = \frac{1}{n^2 \varepsilon_n^{d+2}} \sum_{i, j = 1}^n \eta\!\left(\frac{\|X_i - X_j\|_2}{\varepsilon_n}\right) \bigl(u(X_i) - u(X_j)\bigr)^2,$$

and the continuum weighted Dirichlet energy on $u \in L^2(D, \nu)$ by $G(u) = \int_D \|\nabla u(x)\|_2^2\, \rho(x)^2\,dx$ for $u \in H^1(D)$ and $+\infty$ otherwise. If $\varepsilon_n \to 0$ and

$$\lim_{n \to \infty} \frac{(\log n)^{p_d}}{n^{1/d}\, \varepsilon_n} = 0, \qquad p_d = \begin{cases} 3/4 & \text{if } d = 2, \\ 1/d & \text{if } d \ge 3, \end{cases}$$

then almost surely $G_{n, \varepsilon_n}$ $\Gamma$-converges to $\sigma_\eta\, G$ in the [$TL^2(D)$ topology](tl2-topology-on-point-cloud-functions.md), and every sequence $(\nu_n, u_n)$ with $\sup_n (\|u_n\|_{L^2(\nu_n)} + G_{n, \varepsilon_n}(u_n)) < \infty$ is precompact in $TL^2(D)$.

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [The TL² transport topology on measure–function pairs](tl2-topology-on-point-cloud-functions.md)

## Proof depends on

- [The TL² transport topology on measure–function pairs](tl2-topology-on-point-cloud-functions.md)
- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)

## Sources

- N. García Trillos and D. Slepčev, [A variational approach to the consistency of spectral clustering](https://doi.org/10.1016/j.acha.2016.09.003), *Applied and Computational Harmonic Analysis* 45 (2018), 239–281, Theorem 1.4 and Equations (1.9), (1.18)–(1.19) (pp. 244–248).
- N. García Trillos, M. Gerlach, M. Hein, and D. Slepčev, [Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator](https://doi.org/10.1007/s10208-019-09436-w), *Foundations of Computational Mathematics* 20 (2020), 827–887, §2–§4.
