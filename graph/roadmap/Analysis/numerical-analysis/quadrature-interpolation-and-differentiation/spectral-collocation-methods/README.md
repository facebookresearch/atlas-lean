# Spectral collocation methods

Spectral collocation differentiates a function by differentiating a global interpolant through its values on a grid: a trigonometric interpolant on an equispaced periodic grid, or a polynomial interpolant in Chebyshev points on an interval. The resulting differentiation matrices are dense, and for smooth functions the error decreases faster than any power of the number of points. The Chebyshev differentiation matrix has explicit entries; it is not normal, which is why the stability of spectral time stepping is delicate.

Spectral Galerkin methods for elliptic problems instead seek the approximation in a space of trigonometric or algebraic polynomials and test the weak form of the equation against that space; [Céa's lemma](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md) then reduces the error to a projection estimate. For the periodic problem $-u'' + \gamma u = f$ with $\gamma > 0$, the Galerkin approximation $u_N$ in trigonometric polynomials with frequencies $-N/2 \le k \le N/2 - 1$ satisfies $\|u - u_N\|_{H^1(\mathbb{T})} \le C N^{1-s} |u|_{H^s(\mathbb{T})}$ for $s \ge 1$ (Canuto, Hussaini, Quarteroni and Zang, Sections 6.4.1–6.4.3 (not read; unverified)). With the Chebyshev weight, the homogeneous Dirichlet problem is analysed through the nonsymmetric form $\int_{-1}^{1} u' (v \omega)' \, dx$, which a Hardy-type inequality makes continuous and coercive.

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)
- [Entries of the Chebyshev differentiation matrix](entries-of-the-chebyshev-differentiation-matrix.md)
- [Periodic Fourier spectral interpolation, differentiation and aliasing identity](periodic-fourier-spectral-differentiation-and-aliasing.md)
- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](fourier-spectral-approximation-in-periodic-sobolev-spaces.md)
- [Chebyshev spectral projection and interpolation estimates in weighted Sobolev spaces](chebyshev-projection-sobolev-and-analytic-convergence.md)
- [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md)
- [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md)
- [Error of the weighted $H^1_0$ Jacobi projection](jacobi-weighted-h10-projection-error.md)
- [Error of the projection associated with the Chebyshev-weighted Dirichlet form](chebyshev-dirichlet-form-projection-error.md)
- [Error of the Chebyshev–Galerkin method for $\alpha u - u'' = f$ with Dirichlet conditions](chebyshev-galerkin-dirichlet-error.md)
- [Boundary clustering and explicit CFL time-step scaling of Chebyshev collocation](chebyshev-collocation-cfl-scaling.md)

## Related topics

- [Chebyshev interpolation error on a Bernstein ellipse](../../../approximation-theory/chebyshev-series-and-interpolation/norm-sub-cheb-interp-le-of-analytic.md)
- [Chebyshev series and interpolation](../../../approximation-theory/chebyshev-series-and-interpolation/README.md): the convergence of Chebyshev interpolants of analytic functions.
- [Barycentric interpolation](../polynomial-and-spline-interpolation/barycentric-interpolation/README.md)
- [Numerical differentiation](../numerical-differentiation/README.md): local finite-difference formulas.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Chapter 7, "Fourier spectral methods", and Chapter 8, "Chebyshev spectral methods". <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 9.5, "Trigonometric interpolation", and Section 10.3, "Differentiation matrices". <https://fncbook.com/trig>, <https://fncbook.com/diffmats>
- J. Shen and T. Tang, *Spectral and High-Order Methods with Applications*, Science Press, Beijing, 2006, Section 1.8, "Error estimates of polynomial approximations", and Section 3.7, "Error estimates". <https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf>
- C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006, Chapter 6, Sections 6.4.1–6.4.3, pp. 346–366, and Chapter 7, Section 7.1.2, pp. 404–409 (not read; unverified). <https://doi.org/10.1007/978-3-540-30726-6>
- D. Gottlieb and S. A. Orszag, *Numerical Analysis of Spectral Methods: Theory and Applications*, SIAM, 1977, Chapters 3 and 7, pp. 21–32, 77–90 (not read; unverified). <https://doi.org/10.1137/1.9781611970425>

- [Action on sampled values](cheb-differentiation-mul-vec.md)

- [Exactness on polynomials](cheb-differentiation-mul-vec-polynomial.md)

- [Higher derivatives by matrix powers](cheb-differentiation-pow-mul-vec.md)

- [Cheb Differentiation pow succ eq zero](cheb-differentiation-pow-succ-eq-zero.md)
