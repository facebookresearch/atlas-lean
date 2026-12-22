# Spectral convergence of Fourier and Chebyshev Galerkin methods for elliptic PDEs

One-dimensional periodic Fourier Galerkin methods and weighted Chebyshev Galerkin methods on $(-1, 1)$ satisfy coercivity and Céa-type quasi-optimality, yielding infinite-order spectral convergence for smooth elliptic solutions.

1. (**Periodic 1D Fourier Galerkin**) For the periodic elliptic problem $-u'' + \gamma u = f$ ($\gamma > 0$) on $\mathbb{T}$, the Galerkin solution $u_N$ in trigonometric polynomials over $-N/2 \le k \le N/2 - 1$ satisfies

$$
\|u - u_N\|_{H^1(\mathbb{T})} \le C \, N^{1 - s} |u|_{H^s(\mathbb{T})} \qquad (s \ge 1).
$$

2. (**Chebyshev weighted Galerkin**) Let $w(x) = (1 - x^2)^{-1/2}$, $f \in L^2_w(-1, 1)$, and let $u \in H^1_{w,0}(-1, 1)$ solve $a_w(u, v) = \int_{-1}^{1} f v w\,dx$ for all $v \in H^1_{w,0}(-1, 1)$, with $a_w(u, v) = \int_{-1}^{1} u'(vw)'\,dx$ (the weak form of $-u'' = f$, $u(\pm 1) = 0$). The form $a_w$ is continuous and coercive on $H^1_{w,0}(-1, 1)$ ($\int_{-1}^{1} u'(uw)'\,dx \ge \frac{1}{4} \int_{-1}^{1} |u'|^2 w\,dx$). If $u_N \in \mathcal{P}_N \cap H^1_{w,0}(-1, 1)$ solves the same equation for all $v \in \mathcal{P}_N \cap H^1_{w,0}(-1, 1)$, and $u \in H^s_w(-1, 1)$ with $s \ge 1$, then

$$
\|u - u_N\|_{H^1_w(-1, 1)} \le C \, N^{1 - s} \|u\|_{H^s_w(-1, 1)} \qquad (s \ge 1).
$$

## Depends on

- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](fourier-spectral-approximation-in-periodic-sobolev-spaces.md)
- [Chebyshev spectral projection and interpolation estimates in weighted Sobolev spaces](chebyshev-projection-sobolev-and-analytic-convergence.md)
- [Céa's lemma, infimum form](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)

## Proof depends on

- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](fourier-spectral-approximation-in-periodic-sobolev-spaces.md)
- [Chebyshev spectral projection and interpolation estimates in weighted Sobolev spaces](chebyshev-projection-sobolev-and-analytic-convergence.md)
- [Céa's lemma, infimum form](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)

## Expansion

A complete decomposition requires separate pages for: (1) coercivity and continuity of the nonsymmetric Chebyshev-weighted Dirichlet form $a_w(u, v) = \int_{-1}^1 u'(vw)'\,dx$ on $H^1_{w,0}(-1, 1)$ via weighted Hardy's inequality; (2) polynomial $H^1_{w,0}$-projection error bounds preserving zero boundary values; (3) discrete Gauss–Lobatto quadrature equivalence and Strang-type collocation analysis for Chebyshev pseudospectral methods; and (4) extension of Fourier and Chebyshev spectral Galerkin bounds to tensor-product multidimensional domains $\mathbb{T}^d$ and $(-1, 1)^d$.

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Chapter 6, Sections 6.4.1–6.4.3, pp. 346–366, and Chapter 7, Section 7.1.2, pp. 404–409.
- [D. Gottlieb and S. A. Orszag, *Numerical Analysis of Spectral Methods: Theory and Applications*, SIAM, 1977](https://doi.org/10.1137/1.9781611970425), Chapters 3 and 7, pp. 21–32, 77–90.
