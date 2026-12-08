# Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations

On the 2D periodic torus $\mathbb{T}^2_N$ of side length $2\pi N$ with Fourier cutoff $\Pi_1$ at wave-number $|k| \le 1$, both the 2D conservative stochastic Burgers equation and the 2D anisotropic KPZ equation (with $\operatorname{tr} Q = 0$) are finite-dimensional SDEs with explicit Gaussian stationary laws.

Let $N \ge 1$, let $\mathbb{T}^2_N := (\mathbb{R}/(2\pi N \mathbb{Z}))^2$ with dual lattice $\mathbb{Z}^2_N := N^{-1}\mathbb{Z}^2$, let $\Pi_1$ denote Fourier projection onto modes $0 < |k| \le 1$, and let $\xi$ be space-time white noise on $\mathbb{R}_+ \times \mathbb{T}^2_N$.

1. *(Regularized 2D conservative stochastic Burgers equation, SBE.)* Fix a nonzero drift vector $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$ and coupling $\lambda \neq 0$. The **regularized 2D conservative SBE** is the finite-dimensional SDE on zero-mean Fourier modes:

$$
\partial_t \eta_N = \frac{1}{2} \Delta \eta_N + \lambda\, \Pi_1 (\mathfrak{w} \cdot \nabla)\bigl((\Pi_1 \eta_N)^2\bigr) + (-\Delta)^{1/2} \xi.
$$

Its nonlinear drift is divergence-free with respect to the zero-mean spatial white-noise Gaussian measure $\mu_N$ on $\mathbb{T}^2_N$ ($\mathbb{E}[\hat{\eta}(k)\hat{\eta}(-k)] = 1$), so $\mu_N$ is stationary (and non-reversible when $\lambda \neq 0$).
2. *(Regularized 2D anisotropic KPZ equation, AKPZ.)* Fix a symmetric $2 \times 2$ matrix $Q$ with $\operatorname{tr} Q = 0$ and $Q \neq 0$ (canonically $Q = \operatorname{diag}(1, -1)$) and coupling $\lambda \neq 0$. The **regularized 2D AKPZ equation** is

$$
\partial_t h_N = \frac{1}{2} \Delta h_N + \lambda\, \Pi_1 \bigl(\langle \nabla \Pi_1 h_N, Q \nabla \Pi_1 h_N \rangle\bigr) + \xi.
$$

Because $\operatorname{tr} Q = 0$, integration by parts gives $\int_{\mathbb{T}^2_N} \Delta h\,\langle \nabla h, Q \nabla h \rangle\,dx = 0$ on every Fourier shell, making the zero-mean massless periodic Gaussian free field $\mu_{\mathrm{GFF}, N}$ on $\mathbb{T}^2_N$ ($\mathbb{E}[\hat{h}(k)\hat{h}(-k)] = |k|^{-2}$) an exact stationary measure.

## Depends on

- [Scaling-critical dimension $d = 2$ for stochastic Burgers, KPZ, and multiplicative SHE](../energy-solutions-and-critical-2d-she/critical-dimension-classification-spdes.md)
- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Scaling-critical dimension $d = 2$ for stochastic Burgers, KPZ, and multiplicative SHE](../energy-solutions-and-critical-2d-she/critical-dimension-classification-spdes.md)
- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 1 and Section 2.1, [Wiley](https://doi.org/10.1002/cpa.22108).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Section 2, [Springer](https://doi.org/10.1007/s00220-024-04966-z).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
