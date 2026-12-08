# Fourier Neural Operator (FNO) architecture

A Fourier Neural Operator (FNO) is a neural operator on the periodic torus $\mathbb{T}^d$ whose integral kernel is translation-invariant and parameterized directly in Fourier space as a band-limited matrix multiplier $R_\ell(k)$ on modes $|k|_\infty \le k_{\max}$, enabling fast FFT evaluation on $N^d$-point grids.

Let $d \ge 1$, let $\mathbb{T}^d = (\mathbb{R} / 2\pi \mathbb{Z})^d$ be the $d$-dimensional periodic torus, let $d_a, d_u, d_v \ge 1$ be channel dimensions, let $L \ge 1$ be the depth, let $k_{\max} \in \mathbb{N}$ be the Fourier mode cutoff, and let $\mathcal{Z}_{k_{\max}}$ be the mode set $\{k \in \mathbb{Z}^d : |k|_\infty \le k_{\max}\}$.

**(1) Continuous Fourier integral layer.** Specializing the integral kernel to a translation-invariant convolution $\kappa_\ell(x, y) = \kappa_\ell(x - y)$ with band-limited Fourier coefficients $R_\ell(k) \in \mathbb{C}^{d_v \times d_v}$ supported on $k \in \mathcal{Z}_{k_{\max}}$ (satisfying Hermitian symmetry $R_\ell(-k) = \overline{R_\ell(k)}$ entrywise so real-valued inputs map to real-valued outputs) with Fourier coefficients

$$
\widehat{v}(k) = \frac{1}{(2\pi)^d} \int_{\mathbb{T}^d} v(y)\, e^{-i k \cdot y}\,dy,
$$

defines the Fourier layer

$$
(\mathcal{K}_\ell v)(x) = \mathcal{F}^{-1}\Bigl( R_\ell(k)\,(\mathcal{F} v)(k) \Bigr)(x) = \sum_{k \in \mathcal{Z}_{k_{\max}}} R_\ell(k)\, \widehat{v}(k)\, e^{i k \cdot x},
$$

$$
v_\ell(x) = \sigma\Bigl( W_\ell v_{\ell - 1}(x) + b_\ell(x) + (\mathcal{K}_\ell v_{\ell - 1})(x) \Bigr).
$$

**(2) Discrete pseudo-spectral ($\Psi$-FNO) evaluation on an $N^d$-point grid.** Given any uniform grid on $\mathbb{T}^d$ with $N > 2 k_{\max}$ points per coordinate, replacing $\mathcal{F}$ and $\mathcal{F}^{-1}$ by the $d$-dimensional discrete Fourier transform $\mathcal{F}_N$ and inverse $\mathcal{F}_N^{-1}$ yields the discretized operator $\mathcal{G}_\theta^{(N)}$ using the exact same parameter tensor $\{R_\ell(k)\}_{k \in \mathcal{Z}_{k_{\max}}}$ at every resolution $N > 2 k_{\max}$, at computational cost $O(L (d_v N^d \log N + d_v^2 N^d))$ via the fast Fourier transform (combining the FFTs, the spectral multiplications on $\mathcal{Z}_{k_{\max}}$, and the pointwise $W_\ell v_{\ell - 1}$ matrix-vector products at all $N^d$ grid points).

## Depends on

- [Neural operator integral-kernel architecture](neural-operator-integral-kernel-architecture.md)
- [Periodic convolution](../../../harmonic-analysis/fourier-series/periodic-convolution.md)

## Proof depends on

None.

## Sources

- [Z. Li, N. Kovachki, K. Azizzadenesheli, B. Liu, K. Bhattacharya, A. Stuart and A. Anandkumar, *Fourier Neural Operator for Parametric Partial Differential Equations*, ICLR 2021](https://openreview.net/forum?id=c8P9NQVtmnO), Section 3.
- [N. Kovachki, S. Lanthaler and S. Mishra, *On Universal Approximation and Error Bounds for Fourier Neural Operators*, J. Mach. Learn. Res. 22(290) (2021), 1–76](https://jmlr.org/papers/v22/21-0806.html), Section 2.3.
- [N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. Stuart and A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces With Applications to PDEs*, J. Mach. Learn. Res. 24(89) (2023), 1–97](https://jmlr.org/papers/v24/21-1524.html), Section 4.4.
