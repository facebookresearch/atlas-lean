# Spectral collocation methods

Spectral collocation differentiates a function by differentiating a global interpolant through its values on a grid: a trigonometric interpolant on an equispaced periodic grid, or a polynomial interpolant in Chebyshev points on an interval. The resulting differentiation matrices are dense, and for smooth functions the error decreases faster than any power of the number of points. The Chebyshev differentiation matrix has explicit entries; it is not normal, which is why the stability of spectral time stepping is delicate.

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)
- [Entries of the Chebyshev differentiation matrix](entries-of-the-chebyshev-differentiation-matrix.md)
- [Periodic Fourier spectral interpolation, differentiation and aliasing identity](periodic-fourier-spectral-differentiation-and-aliasing.md)
- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](fourier-spectral-approximation-in-periodic-sobolev-spaces.md)
- [Chebyshev spectral projection and interpolation estimates in weighted Sobolev spaces](chebyshev-projection-sobolev-and-analytic-convergence.md)
- [Spectral convergence of Fourier and Chebyshev Galerkin methods for elliptic PDEs](spectral-galerkin-elliptic-convergence.md)
- [Boundary clustering and explicit CFL time-step scaling of Chebyshev collocation](chebyshev-collocation-cfl-scaling.md)

## Related topics

- [Chebyshev interpolation error on a Bernstein ellipse](../../../approximation-theory/chebyshev-series-and-interpolation/norm-sub-cheb-interp-le-of-analytic.md)
- [Chebyshev series and interpolation](../../../approximation-theory/chebyshev-series-and-interpolation/README.md): the convergence of Chebyshev interpolants of analytic functions.
- [Barycentric interpolation](../../interpolation-and-quadrature/polynomial-and-spline-interpolation/barycentric-interpolation/README.md)
- [Numerical differentiation](../../interpolation-and-quadrature/numerical-differentiation/README.md): local finite-difference formulas.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Chapter 7, "Fourier spectral methods", and Chapter 8, "Chebyshev spectral methods". <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 9.5, "Trigonometric interpolation", and Section 10.3, "Differentiation matrices". <https://fncbook.com/trig>, <https://fncbook.com/diffmats>

- [Action on sampled values](cheb-differentiation-mul-vec.md)

- [Exactness on polynomials](cheb-differentiation-mul-vec-polynomial.md)

- [Higher derivatives by matrix powers](cheb-differentiation-pow-mul-vec.md)

- [Cheb Differentiation pow succ eq zero](cheb-differentiation-pow-succ-eq-zero.md)
