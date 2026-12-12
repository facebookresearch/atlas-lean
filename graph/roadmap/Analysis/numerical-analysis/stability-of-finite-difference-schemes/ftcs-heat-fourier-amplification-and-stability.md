# Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS

The FTCS update operator for the periodic 1D heat equation diagonalizes in the discrete Fourier basis with exact amplification factor $G(\xi) = 1 - 4r \sin^2(\xi / 2)$, and is uniformly stable in both $\ell^2_{\Delta x}$ and $\ell^\infty$ over all grids if and only if $r \le 1/2$.

For the periodic 1D FTCS scheme $u^{n+1} = S_r u^n$ on $N \ge 2$ points ($\Delta x = 2\pi / N$, $r = \Delta t / \Delta x^2 > 0$):

1. (**Exact Fourier symbol**) For each discrete wavenumber $k \in \mathbb{Z}$ with normalized frequency $\xi = k \Delta x = 2\pi k / N$, the Fourier mode $e^{(k)}_j = e^{i k x_j} = e^{i j \xi}$ is an exact eigenvector of $S_r$ with eigenvalue (amplification factor)

$$
G(\xi) = 1 + r (e^{i\xi} - 2 + e^{-i\xi}) = 1 - 2r(1 - \cos\xi) = 1 - 4r \sin^2\!\Bigl(\frac{\xi}{2}\Bigr).
$$

2. (**Exact operator norms**) By discrete Parseval's identity and symmetry of the circulant matrix $S_r$, the $\ell^2_{\Delta x}$-operator norm equals $\|S_r\|_{\ell^2_{\Delta x}} = \max_{0 \le k < N} |G(2\pi k / N)|$, which equals $1$ when $r \le 1/2$ and equals $|1 - 4r| = 4r - 1 > 1$ for every even $N \ge 2$ when $r > 1/2$ (attained at $\xi = \pi$); similarly, the $\ell^\infty$-operator norm equals $\|S_r\|_{\ell^\infty} = |1 - 2r| + 2r$, which equals $1$ if and only if $r \le 1/2$ and equals $4r - 1 > 1$ whenever $r > 1/2$.
3. (**Stability equivalence**) The FTCS scheme is uniformly stable across all mesh sizes $N \ge 2$ on any finite time horizon $[0, T]$ (meaning $\sup_{N \ge 2} \sup_{0 \le n \Delta t \le T} \|S_r^n\| < \infty$ in $\ell^2_{\Delta x}$, and equivalently in $\ell^\infty$, with $\|u^n\| \le \|u^0\|$ for all $n \ge 0$) if and only if $r \le 1/2$.

When $r \le 1/2$, the weights $(r, 1 - 2r, r)$ are nonnegative and sum to $1$, giving the $\ell^\infty$ discrete maximum principle directly by the convex-combination bound.

## Depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)

## Proof depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Convex combination is bounded by the larger modulus](../upwind-advection-of-a-traveling-wave-and-its-nod/abs-convex-combination-le.md)

## Sources

- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 9.6, pp. 192–195.
- [J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004](https://doi.org/10.1137/1.9780898717938), Section 6.3, pp. 140–142.
