# Continuum limit and label-rate / Sobolev thresholds of Laplacian semi-supervised learning

Hard-constraint Laplace learning converges to a continuum Dirichlet–Neumann elliptic PDE when the labelling probability $\beta_n$ satisfies $\beta_n \gg \varepsilon_n^2$ and $n\beta_n \varepsilon_n^d \gg \log n$, whereas below $\beta_n \ll \varepsilon_n^p$ or in the fixed-label probit regime below the Sobolev/bandwidth threshold, discrete minimizers degenerate and lose label information.

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be an open, bounded, connected domain with $C^3$ boundary, smooth positive density $\rho \in C^2(\Omega)$ bounded away from $0$ and $+\infty$, i.i.d. samples $\Omega_n = \{x_1, \dots, x_n\}$, and radial kernel $\eta_\varepsilon(t) = \varepsilon^{-d}\eta(t/\varepsilon)$ satisfying assumptions (A1)–(A3) of Calder–Slepčev–Thorpe (2023).

1. *Hard-constraint Laplace learning with random region labels (Calder–Slepčev–Thorpe 2023, Model 1, Theorems 2.1 and 2.9):* Fix an open compactly contained region $\widetilde{\Omega} \subset\subset \Omega$ with $C^3$ boundary and $g \in C^3(\Omega)$, and select each sample $x_i \in \widetilde{\Omega}$ independently with probability $\beta_n \in (0, 1]$ to form the labelled set $\Gamma_n$. The discrete Laplace learning estimator $u_n \colon \Omega_n \to \mathbb{R}$ minimizes the graph Dirichlet energy $E_{n,\varepsilon}(u) = \frac{1}{n^2 \varepsilon^2}\sum_{x, y \in \Omega_n} \eta_\varepsilon(\|x - y\|_2)(u(x) - u(y))^2$ subject to $u(x) = g(x)$ for all $x \in \Gamma_n$ (equivalently $L_{n,\varepsilon} u_n = 0$ on $\Omega_n \setminus \Gamma_n$, $u_n = g$ on $\Gamma_n$). Let $u \in C^3(\Omega)$ solve the continuum boundary-value problem

$$\operatorname{div}(\rho^2 \nabla u) = 0 \text{ in } \Omega \setminus \widetilde{\Omega}, \qquad u = g \text{ in } \widetilde{\Omega}, \qquad \nabla u \cdot \nu = 0 \text{ on } \partial\Omega.$$

If $\varepsilon_n \to 0$ and $\beta_n \to 0$ with $\beta_n \gg \varepsilon_n^2$ and $n\beta_n \varepsilon_n^d \gg \log n$, then $\frac{1}{n}\sum_{x \in \Omega_n} |u_n(x) - u(x)|^2 \to 0$ almost surely (Theorem 2.1(ii)); moreover, for $\beta_n \ge \varepsilon_n^2$ and any $\varepsilon_n < \vartheta < c$, $\max_{x \in \Omega_n} |u_n(x) - u(x)| \le C\!\left(\frac{\varepsilon_n}{\sqrt{\beta_n}}\log\!\left(\frac{\sqrt{\beta_n}}{\varepsilon_n}\right) + \vartheta\right)$ with probability at least $1 - C n\exp(-c n \varepsilon_n^{d+2}\vartheta^2)$ (Theorem 2.1(i)). Conversely, in the $p = 2$ case of Theorem 2.9, if $\beta_n \ll \varepsilon_n^2$, $n\varepsilon_n^2 \gg \log n$, and $n\varepsilon_n^d \gg \log n$, then almost surely $\{u_n\}$ is precompact in $TL^2$ and every convergent subsequence converges to a constant, losing all label information.

2. *Fixed finite labelled set with fractional probit penalty (Dunlop–Slepčev–Stuart–Thorpe 2020, Theorems 2, 5, and 12):* Let $L = D - W$ be the unnormalized graph Laplacian with $W_{ij} = \eta_\varepsilon(\|x_i - x_j\|_2)$, $\sigma_\eta = \frac{1}{d}\int_{\mathbb{R}^d}\eta(\|h\|_2)\|h\|_2^2\,dh$, scale factor $s_n = \frac{2}{\sigma_\eta n \varepsilon_n^2}$, and fractional operator $A^{(n)} = (s_n L + \tau^2 I)^\alpha$ ($\alpha > 0$, $\tau \ge 0$), whose quadratic form $J_n^{(\alpha, \tau)}(u) = \frac{1}{2n}\langle u, A^{(n)} u\rangle$ $\Gamma$-converges in $TL^2$ to the continuum form of $A = (\mathcal{L} + \tau^2 I)^\alpha$ ($\mathcal{L} u = -\frac{1}{\rho}\operatorname{div}(\rho^2\nabla u)$ with Neumann boundary condition) when $\varepsilon_n \to 0$ satisfies $(\log n)^{p_d} n^{-1/d}/\varepsilon_n \to 0$ (Theorem 2, Eq. (5)). The continuum Gaussian prior $\mathcal{N}(0, (\mathcal{L} + \tau^2 I)^{-\alpha})$ is well-defined on $L^2_\mu$ for $\alpha > d/2$, with draws almost surely in $H^s(\Omega)$ for $s < \alpha - d/2$ and in $C^{0, \gamma}(\Omega)$ for $\gamma < \min(1, \alpha - d)$ when $\alpha > d$ (Theorem 5). For the probit objective $J_p^{(n)}(u) = J_n^{(\alpha, \tau)}(u) - \sum_{j \in Z'} \log \Psi(y_j u_j; \gamma)$ ($\tau > 0$, $\gamma > 0$, normal CDF $\Psi(\cdot; \gamma)$, and binary labels $y_j \in \{\pm 1\}$ on a fixed finite labelled set $Z'$, Labelling Model 2 with $r_n = 1$), if $\alpha < d/2$, or if $\alpha > d/2$ and $\varepsilon_n n^{1/(2\alpha)} \to +\infty$, then almost surely the discrete minimizers $v_n$ converge to $0$ in [$TL^2$](tl2-topology-on-point-cloud-functions.md) (Theorem 12; convergence in the complementary window $\alpha > d/2$, $\varepsilon_n n^{1/(2\alpha)} \to 0$ is noted as open in Remark 13).

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [The TL² transport topology on measure–function pairs](tl2-topology-on-point-cloud-functions.md)
- [García Trillos–Slepčev variational spectral convergence of graph Laplacians](garcia-trillos-slepcev-spectral-convergence.md)

## Proof depends on

- [Gamma-convergence of random geometric graph Dirichlet energies](graph-dirichlet-energy-gamma-convergence.md)
- [García Trillos–Slepčev variational spectral convergence of graph Laplacians](garcia-trillos-slepcev-spectral-convergence.md)

## Sources

- J. Calder, D. Slepčev, and M. Thorpe, [Rates of convergence for Laplacian semi-supervised learning with low labeling rates](https://doi.org/10.1007/s40687-022-00371-x), *Research in the Mathematical Sciences* 10 (2023), Article 10, Equations (2.2)–(2.5) and Theorems 2.1 and 2.9.
- M. M. Dunlop, D. Slepčev, A. M. Stuart, and M. Thorpe, [Large data and zero noise limits of graph-based semi-supervised learning algorithms](https://doi.org/10.1016/j.acha.2019.03.005), *Applied and Computational Harmonic Analysis* 49 (2020), 655–697, Equations (1)–(2), (5)–(6), (8)–(10), Theorems 2, 5, and 12, and Remark 13.
