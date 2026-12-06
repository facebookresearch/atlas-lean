# Sharp noise sensitivity threshold for percolation crossings

The left-right crossing of a large square in critical planar percolation decorrelates under noise exactly when the noise level times the expected size of the spectral sample tends to infinity.

For $R > 1$, let $f_R$ be the $\pm 1$ indicator function of the left-right crossing event of the square $[0, R]^2$ in critical bond percolation on $\mathbb{Z}^2$ or site percolation on the triangular grid, and let $S_{f_R}$ be its spectral sample, the random set of bits with $\mathbb{P}[S_{f_R} = S] = \hat{f}_R(S)^2$. Suppose that $y$ is an $\varepsilon_R$-noisy version of $x$, where $\varepsilon_R \in (0, 1)$ may depend on $R$. If $\lim_{R \to \infty} \mathbb{E}|S_{f_R}|\, \varepsilon_R = \infty$, then

$$
\lim_{R \to \infty} \mathbb{E}[f_R(x) f_R(y)] - \mathbb{E}[f_R(x)]\, \mathbb{E}[f_R(y)] = 0,
$$

while if $\lim_{R \to \infty} \mathbb{E}|S_{f_R}|\, \varepsilon_R = 0$, then $\lim_{R \to \infty} \mathbb{E}[f_R(x) f_R(y)] - \mathbb{E}[f_R(x)^2] = 0$. For the triangular lattice, $\mathbb{E}|S_{f_R}| / \mathbb{E}|S_{f_r}| \asymp (R/r)^{3/4 + o(1)}$ as $R/r \to \infty$ while $r \ge 1$.

## Depends on

- [Noise sensitivity and noise stability of Boolean functions](noise-sensitivity-and-noise-stability-of-boolean-functions.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Proof depends on

- [Bxp triangular of square](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Noise sensitivity and noise stability of Boolean functions](noise-sensitivity-and-noise-stability-of-boolean-functions.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Sources

- C. Garban, G. Pete, and O. Schramm, *The Fourier spectrum of critical percolation*, Acta Math. 205 (2010), 19–104, arXiv:0803.3750, Section 1.3, Corollary 1.2, the definition of $f_R$ before Theorem 1.1, and (1.6), [Springer](https://doi.org/10.1007/s11511-010-0051-x).
