# Fourier weights for the radial Neumann response

Let $a>0$ and let $h$ be continuous real radial Neumann data of zero mean on $r=a$. For $n\ge1$ write

$$c_n=\frac1\pi\int_0^{2\pi}h(\phi)\cos(n\phi)\,d\phi,\qquad s_n=\frac1\pi\int_0^{2\pi}h(\phi)\sin(n\phi)\,d\phi.$$

In the harmonic solution with zero disk integral, the coefficient pair multiplying $r^n\cos(n\theta)$ and $r^n\sin(n\theta)$ is $a^{1-n}(c_n,s_n)/n$. For the exterior solution vanishing at infinity, the pair multiplying $r^{-n}\cos(n\theta)$ and $r^{-n}\sin(n\theta)$ is $-a^{n+1}(c_n,s_n)/n$. Neither normalized expansion has a constant term.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Increasing-radius derivative on a circle](increasing-radius-derivative-on-a-circle.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on


- [Compatibility and constant for radial Neumann data](compatibility-and-constant-for-radial-neumann-data.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the sine and cosine projection formulas use orthogonality over a whole turn.
- [Radial derivative of an interior Fourier mode](interior-mode-radial-derivative.md)
- [Radial derivative of an exterior Fourier mode](exterior-mode-radial-derivative.md)
- [Whole-turn orthogonality of real Fourier modes](whole-turn-fourier-orthogonality.md)

## Expansion

The single-mode derivatives and whole-turn orthogonality give the sine and cosine projections for finite sums. For the interior calculation (6.5.3) and the exterior expansion (6.4.11), justify termwise radial differentiation away from the circle, projection of the resulting infinite series, and passage in those projections to the prescribed continuous radial-derivative trace as $r$ approaches $a$ from the relevant side. Ivrii’s §6.5.1, pp. 230–232, does not justify the trace passage.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=241), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.1, pp. 230–232: (6.5.3) and the coefficient displays immediately before (6.5.6) and after (6.5.8); real Fourier convention in §4.4.1, Proposition 4.4.1 and (4.4.3)–(4.4.4), p. 151. The real coefficient formulas are stated on p. 151; Exercise 4.4.1(a), p. 152, assigns their verification. The Neumann coefficients themselves are given on pp. 231–232.
