# Sobolev smoothing and ill-posedness of the planar Radon transform

On functions supported in the unit disk, the planar Radon transform smooths by half a derivative in Sobolev scale, establishing moderate ill-posedness of exact tomographic inversion under noisy data.

**Theorem.** Let $\Omega = \{x \in \mathbb{R}^2 : |x| \le 1\}$ be the closed unit disk and let $Z = [-1, 1] \times [0, \pi)$. For every real $\alpha \ge 0$, there exist constants $0 < c(\alpha) \le C(\alpha) < \infty$ such that for all smooth functions $f \in C_c^\infty(\Omega)$,

$$c(\alpha)\,\|f\|_{H_0^\alpha(\Omega)} \le \|Rf\|_{H^{\alpha + 1/2}(Z)} \le C(\alpha)\,\|f\|_{H_0^\alpha(\Omega)},$$

where the Sobolev norm on $Z$ is taken in the radial variable $p$ (with $Rf(\cdot, \theta)$ supported in $[-1, 1]$) and integrated over $\theta \in [0, \pi)$,

$$\|g\|_{H^\beta(Z)}^2 = \int_0^\pi \int_{\mathbb{R}} (1 + k^2)^\beta |\mathcal{F}_1 g(k, \theta)|^2\,dk\,d\theta.$$

In particular, the two-sided Sobolev bound shows that inversion of $R$ amplifies radial frequency errors of wave number $k$ proportionally to $|k|^{1/2}$ in $L^2$. Independently, $R : L^2(\Omega) \to L^2(Z)$ extends to a bounded compact operator (so its inverse is unbounded on $L^2(Z)$).

## Expansion

This node summarizes Natterer's Sobolev mapping theorem and compactness of $R$ on the unit disk $\Omega$ for $n = 2$ and requires breaking into leaf prerequisites before statement and proof: (1) definition of the $L^2$-based Sobolev norms on $\mathbb{R}^2$ and on the finite cylinder $Z = [-1, 1] \times [0, \pi)$ via the radial Fourier transform; (2) the polar Plancherel identity relating the radial-$|k|$ integral of $|\hat{f}(k\cos\theta, k\sin\theta)|^2$ over $Z$ to $\|f\|_{L^2}^2$ via the Fourier slice theorem; (3) the compact-support low-frequency bound controlling $|\hat{f}(\xi)|$ for $|\xi| \le 1$ by $\|f\|_{L^2(\Omega)}$ via Cauchy–Schwarz; and (4) compactness of $R : L^2(\Omega) \to L^2(Z)$ via the weakly singular normal operator $(R^* R f)(x) = \int_\Omega |x - y|^{-1} f(y)\,dy$ (for backprojection over $\theta \in [0, \pi)$), which is compact on $L^2(\Omega)$ as the operator-norm limit of Hilbert–Schmidt truncations near the diagonal by the Schur test, though not itself Hilbert–Schmidt (or via the singular value decomposition in the weighted space $L^2(Z, w^{-1})$ with $w(p) = (1 - p^2)^{1/2}$, whose singular values decay as $(m + 1)^{-1/2}$, Natterer Chapter IV).

## Depends on

- [Radon transform on the plane](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md)
- [One-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier1.md)

## Proof depends on

- [Fourier slice theorem and injectivity of the Radon transform on Schwartz functions](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon-can-be-diagonalized-and-pseudo-inv.md)

## Sources

- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter II, Section 5 (Sobolev $1/2$-smoothing estimate) and Chapter IV (ill-posedness, singular value decomposition, and compactness of $R$ on the unit disk), <https://doi.org/10.1137/1.9780898719284>.
- F. Natterer and F. Wübbeling, *Mathematical Methods in Image Reconstruction*, SIAM (2001), Chapter 2 (ill-posedness degree of the Radon transform), <https://doi.org/10.1137/1.9780898718324>.
