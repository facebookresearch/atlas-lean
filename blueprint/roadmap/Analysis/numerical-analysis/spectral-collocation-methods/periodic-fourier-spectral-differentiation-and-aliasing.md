# Periodic Fourier spectral interpolation, differentiation and aliasing identity

Sampling a periodic function on an equispaced $N$-point grid folds high-frequency Fourier modes into resolved wavenumbers by an exact aliasing sum, and differentiating the resulting trigonometric interpolant multiplies each resolved mode by $i k$.

Let $N \ge 2$ be an even integer, let $x_j = 2\pi j / N$ ($j = 0, \dots, N - 1$) be equispaced nodes on $\mathbb{T} = [0, 2\pi)$, and let $u \in C^0(\mathbb{T})$ have absolutely convergent Fourier series $u(x) = \sum_{k \in \mathbb{Z}} \hat{u}_k e^{i k x}$. Define the discrete Fourier coefficients, truncated projection $P_N u$, and trigonometric interpolant $I_N u$ over the resolved frequency range $-N/2 \le k \le N/2 - 1$ by

$$
\tilde{u}_k = \frac{1}{N} \sum_{j=0}^{N-1} u(x_j) e^{-i k x_j}, \qquad (P_N u)(x) = \sum_{k = -N/2}^{N/2 - 1} \hat{u}_k e^{i k x}, \qquad (I_N u)(x) = \sum_{k = -N/2}^{N/2 - 1} \tilde{u}_k e^{i k x}.
$$

Then by discrete orthogonality $\frac{1}{N} \sum_{j=0}^{N-1} e^{i (m - k) x_j} = \mathbf{1}_{N \mid (m - k)}$:

1. (**Exact aliasing identity**) for every $-N/2 \le k \le N/2 - 1$,

$$
\tilde{u}_k = \hat{u}_k + \sum_{m \in \mathbb{Z} \setminus \{0\}} \hat{u}_{k + m N};
$$

2. (**Orthogonality of truncation and aliasing errors**) in $L^2(\mathbb{T})$,

$$
\|u - I_N u\|_{L^2(\mathbb{T})}^2 = \|u - P_N u\|_{L^2(\mathbb{T})}^2 + \|P_N u - I_N u\|_{L^2(\mathbb{T})}^2;
$$

3. (**Spectral differentiation**) the derivative $(I_N u)'$ has Fourier coefficients $i k \tilde{u}_k$ for $-N/2 \le k \le N/2 - 1$, and the real-preserving symmetric spectral derivative operator $D_N u$ sets the unpaired Nyquist coefficient $k = -N/2$ to $0$ (corresponding to differentiating the symmetric split $\frac{1}{2}\tilde{u}_{-N/2}(e^{-i(N/2)x} + e^{i(N/2)x})$ at the grid nodes).

## Depends on

- [Normalized discrete Fourier transform](../../harmonic-analysis/discrete-fourier-analysis/normalization-of-the-discrete-fourier-transform/normalized-dft.md)

## Proof depends on

None.

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Sections 2.1.2–2.1.3, pp. 47–55.
- [L. N. Trefethen, *Spectral Methods in MATLAB*, SIAM, 2000](https://doi.org/10.1137/1.9780898719598), Chapter 3, pp. 17–26.
