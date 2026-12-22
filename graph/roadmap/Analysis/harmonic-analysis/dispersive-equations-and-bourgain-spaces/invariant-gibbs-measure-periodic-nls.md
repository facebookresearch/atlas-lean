# Invariant Gibbs measure for the periodic nonlinear Schrödinger equation

The $L^2$-truncated Gibbs measure for the 1D periodic NLS is a well-defined probability measure on $\bigcap_{s < 1/2} H^s(\mathbb{T})$ and is left invariant by an almost-surely global nonlinear flow constructed via Bourgain's $X^{s,b}$ method.

Consider the one-dimensional periodic nonlinear Schrödinger equation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$,

$$i \partial_t u + \partial_{xx} u = \sigma |u|^{p-2} u,$$

with conserved Hamiltonian

$$E(u) = \frac{1}{2} \int_{\mathbb{T}} |\partial_x u|^2\,dx + \frac{\sigma}{p} \int_{\mathbb{T}} |u|^p\,dx,$$

where either $\sigma = +1$ (defocusing) and $p \ge 4$ is an even integer, or $\sigma = -1$ (focusing) and $p \in \{4, 6\}$. Let $\mu_0$ be the centered Gaussian probability measure induced by the random Fourier series

$$\phi_\omega(x) = \sum_{n \in \mathbb{Z}} \frac{g_n(\omega)}{(1 + 4\pi^2 n^2)^{1/2}} e^{2\pi i n x},$$

where $g_n = X_n + i Y_n$ with $(X_n, Y_n)_{n \in \mathbb{Z}}$ independent standard real $\mathcal{N}(0, 1)$ random variables (so $\mathbb{E}|g_n|^2 = 2$, matching the factor $\frac{1}{2}$ in $\exp(-\frac{1}{2}\|u\|_{L^2}^2 - \frac{1}{2}\|\partial_x u\|_{L^2}^2)$); $\mu_0$ is supported on $\bigcap_{s < 1/2} H^s(\mathbb{T})$. Fix a mass cutoff $B > 0$ (assuming $B$ is sufficiently small in the $L^2$-critical focusing case $\sigma = -1$, $p = 6$).

1. **Normalizability (Lebowitz–Rose–Speer):** The truncated Gibbs weight in the display below belongs to $L^1(\mu_0)$, defining a Borel probability measure $\rho$ on $\bigcap_{s < 1/2} H^s(\mathbb{T})$ by

$$d\rho(u) = Z^{-1} \mathbf{1}_{\{\|u\|_{L^2(\mathbb{T})} \le B\}} \exp\left(-\frac{\sigma}{p} \int_{\mathbb{T}} |u(x)|^p\,dx\right) d\mu_0(u).$$

2. **Almost-sure global well-posedness and invariance (Bourgain):** There exists a measurable set $\Sigma \subseteq \bigcap_{s < 1/2} H^s(\mathbb{T})$ with $\rho(\Sigma) = 1$ such that for every $u_0 \in \Sigma$ and every $s < 1/2$, the Cauchy problem has a global solution $\Phi_t(u_0) \in C(\mathbb{R}; H^s(\mathbb{T}))$, unique in the $X^{s,b}$ restriction space of the local theory (obtained as the limit of finite-dimensional Galerkin truncations in $X^{s,b}$), and $\rho(\Phi_t^{-1}(E)) = \rho(E)$ for every Borel set $E$ and all $t \in \mathbb{R}$.

## Depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)

## Proof depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Embedding, Duhamel, and transference estimates in $X^{s,b}$ spaces](bourgain-xsb-embedding-and-duhamel-estimate.md)
- [Discrete Fourier restriction on the paraboloid via decoupling](../fourier-decoupling/discrete-paraboloid-restriction-decoupling.md)
- [Low-regularity well-posedness for nonlinear Schrödinger equations](low-regularity-nls-well-posedness.md)
- [Expectation of the coordinate under a real Gaussian law](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/expectation-of-the-real-gaussian-coordinate.md)
- [Variance of the coordinate under a real Gaussian law](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/variance-of-the-real-gaussian-coordinate.md)
- [Squared norm of a complex number](../../complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)

## Expansion

Decompose the construction and invariance proof into: (1) Sobolev regularity and hypercontractivity tail bounds for the Gaussian free field $\mu_0$ on $\mathbb{T}$, (2) $L^1(\mu_0)$ integrability of the focusing Gibbs weight under the $L^2$-ball cutoff (Lebowitz–Rose–Speer 1988), (3) Liouville invariance of the finite-dimensional Fourier-truncated Gibbs measure $\rho_N$ under the Galerkin NLS ODE, and (4) Bourgain's probabilistic globalization combining uniform local $X^{s,b}$ approximation of the Galerkin flow with measure invariance of $\rho_N$ to control the growth of the $H^s$ norm on arbitrary time intervals. A higher-dimensional expansion treats the Wick-renormalized 2D defocusing cubic NLS (Bourgain 1996).

- Second moment of the complex Gaussian coefficient $g_n$.

## Sources

- J. L. Lebowitz, H. A. Rose, and E. R. Speer, *Statistical mechanics of the nonlinear Schrödinger equation*, J. Stat. Phys. 50(3–4) (1988), 657–687, [DOI: 10.1007/bf01026495](https://doi.org/10.1007/bf01026495).
- J. Bourgain, *Periodic nonlinear Schrödinger equation and invariant measures*, Comm. Math. Phys. 166(1) (1994), 1–26, [DOI: 10.1007/bf02099299](https://doi.org/10.1007/bf02099299).
- J. Bourgain, *Invariant measures for the 2D-defocusing nonlinear Schrödinger equation*, Comm. Math. Phys. 176(2) (1996), 421–445, [DOI: 10.1007/bf02099556](https://doi.org/10.1007/bf02099556).
