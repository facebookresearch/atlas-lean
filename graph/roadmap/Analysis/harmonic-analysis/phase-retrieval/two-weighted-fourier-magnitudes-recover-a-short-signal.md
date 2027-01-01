# Two sampled Fourier magnitudes recover a compactly supported complex signal

Let $I=[a,a+L]$ be a known interval with $L>0$, let $\beta\ne0$ be real, and choose an angular-frequency spacing $0<\Delta\le\pi/L$. For a complex $L^2$ signal $f$ supported in $I$, put

$$
 F(z)=\int_I f(t)e^{-izt}\,dt.
$$

Together, the two doubly infinite records $\{|F(n\Delta)|\}_{n\in\mathbb Z}$ and $\{|F(n\Delta+i\beta)|\}_{n\in\mathbb Z}$, with their indices retained, determine $f$ almost everywhere up to one constant complex factor of modulus one. The second record is the ordinary Fourier magnitude of $e^{\beta t}f(t)$ on the same grid. Neither record by itself suffices, even at all real frequencies instead of on the grid. This is uniqueness for exact data; no stability estimate or necessity of this spacing for the combined measurements is asserted.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md): signals equal up to a constant factor of modulus one.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): complex $L^2$ signals, extended by zero outside $I$.
- [The Fourier–Laplace transform of an integrable compactly supported function is entire](../fourier-transform/fourier-laplace-transform/differentiable-fourier-laplace.md): $F$ is an entire function.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the Fourier transform of an autocorrelation.
- [Uniqueness of Fourier coefficients in L²](../fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): recovering a compactly supported function from its Fourier coefficients on a period.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): extending identities between entire functions from a line to the plane.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): density of polynomials in an exponential on a compact interval.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): a square-integrable function with zero Fourier transform vanishes almost everywhere.

## Related topics

- [Holomorphic phase retrieval via arithmetic progressions](holomorphic-phase-retrieval-via-arithmetic-progressions.md): two lines do not give uniqueness for general entire-function spaces containing every complex exponential.

## Expansion

A good expansion links:

- The Fourier transform of the autocorrelation of $e^{bt}f$ is $|F(\xi+ib)|^2$; no page yet. Related: [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md).
- Sampling at spacing $\Delta\le\pi/L$ determines an integrable function supported in $[-L,L]$ from its Fourier transform on the grid: [Uniqueness of Fourier coefficients in L²](../fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md).
- The reflection $H^\#_b(z)=\overline{H(\bar z+2ib)}$ of an entire function is entire and equals $\overline H$ on the line $\operatorname{Im}z=b$; no page yet. Related: [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md).
- Equal magnitudes on two horizontal lines give $F(w)G(w+2i\beta)=G(w)F(w+2i\beta)$ for all $w$; no page yet.
- Polynomials in $e^{2\beta t}$ are uniformly dense in the continuous functions on a compact interval: [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md).
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md), for the case of a vanishing transform.
- Reflection with conjugation, $t\mapsto\overline{f(2a+L-t)}$, keeps every Fourier magnitude, which shows that one record alone does not suffice; no page yet.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=201), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, (5.2.B.1), printed p. 191, and (5.2.B.7), printed p. 193, for the complex-frequency Fourier and one-sided Laplace conventions; the Fourier normalization here omits the fixed prefactor. The main result is derived here.
