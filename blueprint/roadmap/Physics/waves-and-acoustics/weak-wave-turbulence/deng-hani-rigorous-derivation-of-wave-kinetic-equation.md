# Deng–Hani rigorous derivation of the wave kinetic equation from cubic NLS

For the cubic nonlinear Schrödinger equation on a generic irrational torus in dimension $d \ge 3$ with random Gaussian initial data, the expected Fourier energy spectrum converges under the scaling law $\alpha L = 1$ to the solution of the four-wave kinetic equation on an $O(1)$ fraction of the kinetic timescale.

**Theorem (Deng–Hani, Theorem 1.1).** Let $d \ge 3$ and let $\beta = (\beta_1, \dots, \beta_d) \in (\mathbb{R}_+)^d \setminus Z$ lie outside the explicit Diophantine Lebesgue-null set $Z$. On the torus $\mathbb{T}_L^d = [0, L]^d$ with twisted Laplacian $\Delta_\beta = (2\pi)^{-1} \sum_{j=1}^d \beta_j \partial_j^2$, consider the cubic nonlinear Schrödinger equation

$$
(\mathrm{i}\partial_t - \Delta_\beta) u + \lambda^2 |u|^2 u = 0, \qquad u(0, x) = u_{\mathrm{in}}(x),
$$

with well-prepared random initial data $u_{\mathrm{in}}(x) = L^{-d} \sum_{k \in \mathbb{Z}_L^d} \sqrt{n_{\mathrm{in}}(k)}\, \eta_k(\omega)\, e^{2\pi \mathrm{i} k \cdot x}$, where $\mathbb{Z}_L^d := (L^{-1}\mathbb{Z})^d$, $n_{\mathrm{in}} \in \mathcal{S}(\mathbb{R}^d)$ is nonnegative, and $\{\eta_k\}$ are i.i.d. centered normalized complex Gaussians. Impose the scaling law $\lambda = L^{(d-1)/2}$, so that the effective nonlinearity strength is $\alpha := \lambda^2 L^{-d} = L^{-1}$ ($\alpha L = 1$) and the kinetic timescale is $T_{\mathrm{kin}} := \frac{1}{2\alpha^2} = \frac{L^2}{2}$.

Fix $A \ge 40d$, and let $n(\tau, k)$ be the unique local solution on $[0, \delta]$ (for $\delta > 0$ sufficiently small depending on $A, \beta, n_{\mathrm{in}}$) of the four-wave kinetic equation $\partial_\tau n = \mathcal{K}(n, n, n)$ with initial datum $n_{\mathrm{in}}$, dispersion $|k|_\beta^2 = \sum_{j=1}^d \beta_j k_j^2$, and unit prefactor normalization (i.e., $4\pi |T|^2 = 1$):

$$
\mathcal{K}(n, n, n)(k) := \int_{(\mathbb{R}^d)^3} \left( n_1 n_2 n_3 + n_k n_1 n_3 - n_k n_2 n_3 - n_k n_1 n_2 \right) \delta(k_1 - k_2 + k_3 - k) \, \delta(|k_1|_\beta^2 - |k_2|_\beta^2 + |k_3|_\beta^2 - |k|_\beta^2) \, dk_1 \, dk_2 \, dk_3.
$$

Then for sufficiently large $L$:

1. With probability at least $1 - L^{-A}$, the NLS Cauchy problem has a smooth solution on $[0, \delta T_{\mathrm{kin}}]$.
2. Defining $|\widehat{u}(\tau T_{\mathrm{kin}}, k)|^2 := 0$ on the complement of that high-probability event, there exist $\nu = \nu(d) > 0$ and $C > 0$ independent of $L$ such that

$$
\sup_{\tau \in [0, \delta]} \sup_{k \in \mathbb{Z}_L^d} \left| \mathbb{E}\left[|\widehat{u}(\tau T_{\mathrm{kin}}, k)|^2\right] - n(\tau, k) \right| \le C L^{-\nu} \xrightarrow[L \to \infty]{} 0.
$$

## Depends on

- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)
- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Proof depends on

- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)
- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Expansion

A complete expansion decomposes the Deng–Hani proof into: (1) local well-posedness and quantitative regularity of the four-wave kinetic equation on $[0, \delta]$; (2) Feynman-diagram / Duhamel tree expansion of the NLS solution up to order $N \sim \log L$ plus an explicit remainder equation; (3) classification of Wick pairings into regular (dominant ladder) couples versus non-regular couples; (4) Diophantine lattice-point counting bounds on resonant and near-resonant four-wave surfaces on generic tori; (5) random tensor norm estimates and hypercontractivity bounds controlling non-leading molecules; and (6) contraction closure for the remainder in $X^{s,b}$-type spaces up to $T = \delta T_{\mathrm{kin}}$.

## Sources

- Y. Deng and Z. Hani, *Full derivation of the wave kinetic equation*, Invent. Math. 233(2) (2023), 543–724, Theorem 1.1, [DOI:10.1007/s00222-023-01189-2](https://doi.org/10.1007/s00222-023-01189-2).
- Y. Deng and Z. Hani, *On the derivation of the wave kinetic equation for NLS*, Forum Math. Pi 9 (2021), e6, Theorem 1.1, [DOI:10.1017/fmp.2021.6](https://doi.org/10.1017/fmp.2021.6).
