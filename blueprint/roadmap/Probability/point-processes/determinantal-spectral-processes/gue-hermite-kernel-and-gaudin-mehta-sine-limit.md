# GUE Hermite determinantal kernel and the Gaudin–Mehta sine-kernel bulk limit

The eigenvalues of an $N \times N$ GUE matrix form a determinantal point process with Hermite Christoffel–Darboux kernel $K_N$, which rescales at any bulk point $E \in (-2, 2)$ to the universal Dyson sine kernel $\frac{\sin(\pi(u - v))}{\pi(u - v)}$.

Let $H_N$ be an $N \times N$ normalized GUE random matrix with eigenvalues $\lambda_1, \dots, \lambda_N$, and let $(\psi_k)_{k \ge 0}$ be the orthonormal Hermite oscillator wavefunctions on $L^2(\mathbb{R}, dx)$ associated with weight $e^{-x^2/2}$. Then:

1. **Hermite determinantal structure:** the unordered eigenvalue point process $\Xi_N = \sum_{i=1}^N \delta_{\lambda_i}$ is determinantal on $\mathbb{R}$ with projection kernel $K_N(x, y) = \sqrt{N}\, \tilde{K}_N(\sqrt{N} x, \sqrt{N} y)$, where $\tilde{K}_N(u, v) = \sum_{k=0}^{N-1} \psi_k(u) \psi_k(v)$ obeys the Christoffel–Darboux identity.

2. **Gaudin–Mehta bulk sine-kernel limit:** fix any bulk energy $E \in (-2, 2)$ where the semicircle density $\rho_{\mathrm{sc}}(E) = \frac{1}{2\pi}\sqrt{4 - E^2} > 0$. Then uniformly on compact subsets of $\mathbb{R}^2$,

    $$
    \lim_{N \to \infty} \frac{1}{N \rho_{\mathrm{sc}}(E)} K_N\left(E + \frac{u}{N \rho_{\mathrm{sc}}(E)},\; E + \frac{v}{N \rho_{\mathrm{sc}}(E)}\right) = K_{\mathrm{sine}}(u, v) := \frac{\sin(\pi(u - v))}{\pi(u - v)},
    $$

    with $K_{\mathrm{sine}}(u, u) = 1$, so the locally rescaled bulk eigenvalues converge weakly to the sine determinantal point process.

## Depends on

- [Semicircle distribution defined by its density](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-real.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Proof depends on

- [Semicircle distribution defined by its density](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-real.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 3, Section 3.2, Theorem 3.2.1 and Section 3.5, Theorem 3.5.1 (pp. 122–135).
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.6, Theorem 2.6.4.
