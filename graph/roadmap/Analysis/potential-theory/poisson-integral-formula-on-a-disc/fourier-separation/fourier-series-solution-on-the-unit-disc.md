# Fourier-series solution of the unit-disc Dirichlet problem

Let $g$ be real, continuous and $2\pi$-periodic. Write its real Fourier coefficients as

$$a_n=\frac1\pi\int_{-\pi}^{\pi}g(\alpha)\cos(n\alpha)\,d\alpha\quad(n\ge0),\qquad b_n=\frac1\pi\int_{-\pi}^{\pi}g(\alpha)\sin(n\alpha)\,d\alpha\quad(n\ge1).$$

Suppose the Fourier series $a_0/2+\sum_{n\ge1}\bigl(a_n\cos(n\theta)+b_n\sin(n\theta)\bigr)$ represents $g(\theta)$ at each boundary angle. Then the harmonic solution with boundary data $g$ on the unit circle is given in the disc by

$$u(r,\theta)=\frac{a_0}{2}+\sum_{n=1}^{\infty}r^n\bigl(a_n\cos(n\theta)+b_n\sin(n\theta)\bigr),\qquad 0\le r<1.$$

## Depends on

- [Dirichlet boundary data in polar coordinates on the unit disc](boundary-data-in-polar-coordinates.md)
- [Symmetric Fourier partial sums](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-partial-sum.md): each real sine–cosine pair combines the positive and negative frequencies of the same order.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): the real modes are summed in increasing $n$.

## Proof depends on

- [Separated harmonic modes bounded at the center of the disc](separated-modes-bounded-at-the-center.md): normalization at the circle leaves the multiplier $r^n$ for both terms of order $n$.
- [Linear combinations of harmonic functions are harmonic](../../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): each finite combination of the regular modes is harmonic.
- [Poisson integral identity for the damped Fourier series](poisson-integral-identity-for-the-damped-fourier-series.md)
- [Dirichlet problem on a disc](../dirichlet-problem-poisson-extension.md)

## Related topics

- [Dirichlet problem on a disc](../dirichlet-problem-poisson-extension.md): constructs a harmonic extension of continuous data by the Poisson integral rather than by the separated Fourier modes.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.10.1, equation (4.26), p. 264, and §4.10.2, pp. 265–266, especially the series solution and the coefficient integrals immediately before Example 4.10.1.
